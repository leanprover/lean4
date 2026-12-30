// Lean compiler output
// Module: Lean.Elab.BuiltinDo.For
// Imports: meta import Init.Data.Erased public import Lean.Elab.BuiltinDo.Basic meta import Lean.Parser.Do meta import Std.WP.Gadget.ForIn import Init.Control.Do import Init.While import Lean.Meta.ProdN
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
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkProdMkN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_mkPureApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Do_elabDoSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_enterLoopBody___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_bindMutVarsFromTuple(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addLocalVarInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdentFrom(lean_object*, lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Pi_instInhabited___redArg___lam__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_exprToSyntax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Elab_macroAttribute;
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Macro_throwUnsupported___redArg(lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_isNone(lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Macro_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray2___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isIdent(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Elab_Do_MutVar_getId(lean_object*);
struct lean_results_1 l_Lean_Meta_getFVarFromUserName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_addTermInfo_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_MutVar_stateValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isLevelDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkNone(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkSome(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* l_Array_mkArray3___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkIdent(lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTermEnsuringType(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescope(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Expr_getForallArity(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_SepArray_ofElems(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getProdFields(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_bindMutVarsFromTupleExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_mkMonadApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkSimpleThunk(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_mkBindApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_mkInstMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_checkMutVarsForShadowing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_inferControlInfoSeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getReturnCont___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_DoElemCont_ensureUnitAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Do_experimental_intrinsic;
extern lean_object* l_Lean_Elab_Do_doElemElabAttribute;
static const lean_string_object l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___closed__1 = (const lean_object*)&l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explicit"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Std.toStream"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__3_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toStream"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__6_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__7_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(165, 78, 6, 120, 105, 250, 102, 183)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__7_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ToStream"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__8 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__8_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__9_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(131, 221, 81, 225, 58, 10, 156, 107)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__9_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(10, 224, 141, 229, 184, 244, 208, 180)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__9 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__9_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__10 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__10_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__11 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__11_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__12 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__12_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__14 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__14_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "__s"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__16 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__16_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__16_value),LEAN_SCALAR_PTR_LITERAL(222, 33, 185, 180, 14, 135, 99, 223)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__17 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__17_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doSeqItem"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__18 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__18_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doLet"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__19 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__19_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "let"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__20 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__20_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mut"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__21 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__21_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__22 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__22_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__24 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__24_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letIdDecl"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__25 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__25_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "letId"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__26 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__26_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__27 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__27_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doSeqIndent"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__28 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__28_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doMatch"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__29 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__29_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "match"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "matchDiscr"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__31 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__31_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Std.Stream.next\?"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__32 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__32_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Stream"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__34 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__34_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "next\?"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__35 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__35_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__34_value),LEAN_SCALAR_PTR_LITERAL(131, 33, 225, 197, 4, 77, 215, 237)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__35_value),LEAN_SCALAR_PTR_LITERAL(223, 69, 181, 194, 149, 37, 29, 54)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__37 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__37_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__37_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__38 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__38_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "with"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__40 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__40_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "matchAlt"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__41 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__41_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "|"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__43 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__43_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__43_value),LEAN_SCALAR_PTR_LITERAL(73, 239, 30, 105, 8, 60, 178, 241)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__45 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__45_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__46 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__46_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__47_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__46_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__47_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__43_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__47 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__47_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__47_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__48 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__48_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__48_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__49 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__49_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=>"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doBreak"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__51 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__51_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "break"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__52 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__52_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "some"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__53 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__53_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__53_value),LEAN_SCALAR_PTR_LITERAL(37, 202, 7, 33, 103, 74, 114, 212)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__55 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__55_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__56_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__46_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__56_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__53_value),LEAN_SCALAR_PTR_LITERAL(89, 148, 40, 55, 221, 242, 231, 67)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__56 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__56_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__56_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__57 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__57_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__57_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__58 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__58_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "tuple"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__59 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__59_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__60 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__60_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__61 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__61_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__62 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__62_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__62_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__63 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__63_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__64 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__64_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__67 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__67_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__68 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__68_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "s'"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__69 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__69_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__69_value),LEAN_SCALAR_PTR_LITERAL(203, 110, 194, 112, 150, 40, 11, 92)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__71 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__71_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__72 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__72_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doReassign"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__73 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__73_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "letIdDeclNoBinders"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__74 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__74_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doNested"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__75 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__75_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "do"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "The proof annotation here has not been implemented yet."};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__77 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__77_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doForDecl"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__3_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(149, 147, 251, 147, 43, 72, 7, 132)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_expandDoFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doFor"};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__0 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 12, 178, 2, 144, 97, 71, 235)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__1 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__2_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__2_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__2_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__75_value),LEAN_SCALAR_PTR_LITERAL(220, 154, 41, 109, 103, 76, 110, 63)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__2 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__3_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__3_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__3_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__28_value),LEAN_SCALAR_PTR_LITERAL(93, 115, 138, 230, 225, 195, 43, 46)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__3 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__3_value;
static const lean_array_object l_Lean_Elab_Do_expandDoFor___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__4 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__4_value;
static const lean_string_object l_Lean_Elab_Do_expandDoFor___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "in"};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__5 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__6_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__6_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__6_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__18_value),LEAN_SCALAR_PTR_LITERAL(10, 94, 50, 120, 46, 251, 13, 13)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__6 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__6_value;
static const lean_string_object l_Lean_Elab_Do_expandDoFor___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "for"};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__7 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__7_value;
static const lean_string_object l_Lean_Elab_Do_expandDoFor___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__8 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__8_value;
static const lean_array_object l_Lean_Elab_Do_expandDoFor___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__9 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__10_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__10_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__10_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__10 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__11_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__11_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__11_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__29_value),LEAN_SCALAR_PTR_LITERAL(29, 50, 175, 23, 122, 111, 148, 60)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__11 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__12_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__12_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__12_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__31_value),LEAN_SCALAR_PTR_LITERAL(99, 51, 127, 238, 206, 239, 57, 130)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__12 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__12_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__13_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__13_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__13_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__40_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__13 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__13_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__14_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__14_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__14_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__41_value),LEAN_SCALAR_PTR_LITERAL(178, 0, 203, 112, 215, 49, 100, 229)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__14 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__14_value;
static const lean_string_object l_Lean_Elab_Do_expandDoFor___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "The `invariant` clause takes a `for` loop over a single collection."};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__15 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__15_value;
static const lean_string_object l_Lean_Elab_Do_expandDoFor___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "doLoopDecreasing"};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__16 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__16_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__17_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__17_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__17_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__16_value),LEAN_SCALAR_PTR_LITERAL(0, 112, 64, 8, 91, 183, 41, 148)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__17 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__17_value;
static const lean_string_object l_Lean_Elab_Do_expandDoFor___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "doLoopInvariant"};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__18 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__18_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__19_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__19_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__19_value_aux_2),((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__18_value),LEAN_SCALAR_PTR_LITERAL(207, 155, 107, 150, 202, 64, 185, 181)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__19 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__19_value;
static const lean_string_object l_Lean_Elab_Do_expandDoFor___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__20 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__20_value;
static const lean_ctor_object l_Lean_Elab_Do_expandDoFor___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__20_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Elab_Do_expandDoFor___closed__21 = (const lean_object*)&l_Lean_Elab_Do_expandDoFor___closed__21_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoFor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoFor___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "expandDoFor"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__67_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 157, 21, 52, 135, 185, 36, 254)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 129, .m_capacity = 129, .m_length = 128, .m_data = "The `invariant` clause is stated over this class, which says that iterating the container produces its elements without effects."};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__2;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__3;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__4 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__4_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "PureForIn"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__5 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(225, 148, 172, 135, 227, 248, 47, 24)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(147, 246, 122, 181, 55, 202, 108, 55)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__6 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__6_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "PureForIn'"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__7 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(225, 148, 172, 135, 227, 248, 47, 24)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(53, 225, 86, 37, 42, 243, 162, 173)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__8 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "WP"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "MonadicWP"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 201, 27, 53, 82, 85, 158, 17)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(16, 148, 195, 218, 162, 111, 73, 198)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "The "};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = " of a loop in this monad takes "};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__3;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = ", and this clause has "};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__4 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__5;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = ". The loop's mutable variables are named without binding them."};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__6 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__7;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " binders"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__8 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__9;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "one binder"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__10 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__10_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__11;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " arguments"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__12 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__12_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__13;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "one argument"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__14 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__14_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__15;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "arrow"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 146, 143, 73, 122, 115, 5, 207)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "→"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "fun"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 155, 133, 242, 71, 132, 191, 97)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "basicFun"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__2_value),LEAN_SCALAR_PTR_LITERAL(209, 134, 40, 160, 122, 195, 31, 223)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "typeAscription"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__4 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__4_value),LEAN_SCALAR_PTR_LITERAL(247, 209, 88, 141, 5, 195, 49, 74)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__60_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__7_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__7_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__67_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__7 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__7_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__8 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__9_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__68_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__9 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__9_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__10 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__10_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__11_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__11_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__11 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__11_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__11_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__12 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__12_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__12_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__13 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__10_value),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__13_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__14 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__8_value),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__14_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__15 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__15_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "anonymousCtor"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 53, 154, 97, 179, 232, 94, 186)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__2_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__3 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__20_value),LEAN_SCALAR_PTR_LITERAL(155, 166, 195, 152, 24, 103, 8, 2)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__22_value),LEAN_SCALAR_PTR_LITERAL(5, 186, 227, 151, 19, 40, 136, 241)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letPosOpt"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(13, 132, 14, 49, 4, 8, 42, 150)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letOpts"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 1, 144, 69, 191, 58, 68, 133)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "letOptZeta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__7_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(148, 93, 13, 106, 177, 18, 68, 205)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zeta"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__9_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__24_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__25_value),LEAN_SCALAR_PTR_LITERAL(82, 96, 243, 36, 251, 209, 136, 237)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__26_value),LEAN_SCALAR_PTR_LITERAL(67, 92, 92, 51, 38, 250, 60, 190)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Erased.out"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__13 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__13_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__14;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Erased"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__15 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__15_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "out"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__16 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__16_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__15_value),LEAN_SCALAR_PTR_LITERAL(186, 40, 6, 0, 4, 37, 246, 41)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__17_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__16_value),LEAN_SCALAR_PTR_LITERAL(70, 156, 171, 40, 156, 218, 101, 45)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__17 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__17_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__17_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__18 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__18_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__18_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__19 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__19_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__20 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__20_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkStateFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkStateFun___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "open"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__0_value),LEAN_SCALAR_PTR_LITERAL(77, 46, 79, 112, 232, 100, 17, 35)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__2_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "openScoped"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__3 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__2_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__3_value),LEAN_SCALAR_PTR_LITERAL(55, 166, 237, 23, 37, 47, 5, 133)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "scoped"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__5 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__5_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Std.WP"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__6 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__7;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 201, 27, 53, 82, 85, 158, 17)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__8 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__8_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__9 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__10 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__10_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Lean.Order"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__11 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__12;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Order"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__13 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__13_value),LEAN_SCALAR_PTR_LITERAL(47, 93, 74, 241, 117, 210, 202, 6)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__14 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__14_value)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__15 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__15_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__16 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__16_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 81, .m_capacity = 81, .m_length = 80, .m_data = "a loop annotation elaborates to a `vcgen` gadget; add `import Std.WP` to use it."};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__17 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__17_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__18;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__0_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 164, .m_capacity = 164, .m_length = 162, .m_data = "The `invariant` clause takes no type ascription covering all its binders; ascribe the type on an individual binder, as in `invariant (pref : List α) suff => ...`."};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "invariant"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__0_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Gadget"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__1_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "forInPureWithInvariant"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 201, 27, 53, 82, 85, 158, 17)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__1_value),LEAN_SCALAR_PTR_LITERAL(193, 119, 194, 233, 172, 109, 107, 25)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__2_value),LEAN_SCALAR_PTR_LITERAL(183, 165, 133, 99, 223, 97, 236, 183)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "forInPureWithInvariant'"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__4 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 201, 27, 53, 82, 85, 158, 17)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__1_value),LEAN_SCALAR_PTR_LITERAL(193, 119, 194, 233, 172, 109, 107, 25)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__4_value),LEAN_SCALAR_PTR_LITERAL(107, 130, 88, 65, 130, 23, 203, 175)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 108, .m_capacity = 108, .m_length = 107, .m_data = "The `invariant` clause takes at least two binders: the elements consumed so far and the elements remaining."};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__6 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "measure"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "WhileInvariant"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 201, 27, 53, 82, 85, 158, 17)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 42, 207, 185, 94, 183, 123, 103)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(249, 129, 117, 90, 117, 252, 244, 94)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "forInLoopWithVariant"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 201, 27, 53, 82, 85, 158, 17)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__1_value),LEAN_SCALAR_PTR_LITERAL(193, 119, 194, 233, 172, 109, 107, 25)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__0_value),LEAN_SCALAR_PTR_LITERAL(31, 161, 208, 243, 4, 56, 187, 242)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "forInLoopWithInvariant"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__2 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 201, 27, 53, 82, 85, 158, 17)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__1_value),LEAN_SCALAR_PTR_LITERAL(193, 119, 194, 233, 172, 109, 107, 25)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__2_value),LEAN_SCALAR_PTR_LITERAL(86, 62, 119, 157, 208, 178, 34, 119)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "forInLoopWithInvariantAndVariant"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__4 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 201, 27, 53, 82, 85, 158, 17)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__1_value),LEAN_SCALAR_PTR_LITERAL(193, 119, 194, 233, 172, 109, 107, 25)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__4_value),LEAN_SCALAR_PTR_LITERAL(100, 75, 86, 181, 82, 124, 122, 58)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5_value;
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "__exit"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__6 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__6_value),LEAN_SCALAR_PTR_LITERAL(225, 46, 225, 83, 109, 75, 189, 208)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__7 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__7_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30_value),LEAN_SCALAR_PTR_LITERAL(9, 208, 235, 82, 91, 230, 203, 159)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoFor_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoFor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__11___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__2___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__2___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(87, 186, 243, 194, 96, 12, 218, 7)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoFor___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___closed__3;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Early returning "};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__2___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoFor___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___closed__5;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = " but the info said there is no early return"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___closed__6 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__2___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoFor___lam__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoFor_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoFor_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(168, 60, 211, 188, 58, 220, 100, 184)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Break"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "runK"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__2_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "match_1"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___closed__3 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(25, 204, 143, 3, 84, 67, 92, 151)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 178, 64, 100, 79, 118, 122, 28)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__3_value),LEAN_SCALAR_PTR_LITERAL(199, 194, 234, 57, 172, 104, 157, 179)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__4_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "r"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___closed__5 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__5_value),LEAN_SCALAR_PTR_LITERAL(201, 206, 29, 183, 206, 15, 98, 41)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___closed__6 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__4___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__4(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "done"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__5___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__5___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "yield"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__6___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ForInStep"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__9___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__9___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(153, 23, 255, 201, 194, 179, 65, 111)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__9___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__9___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__9___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__10___boxed(lean_object**);
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Membership"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__11___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__11___closed__0_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___lam__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mem"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__11___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__11___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__11___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__11___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 217, 109, 94, 255, 55, 82, 109)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___lam__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__11___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__11___closed__1_value),LEAN_SCALAR_PTR_LITERAL(224, 90, 126, 237, 128, 148, 153, 69)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___lam__11___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__11___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__11___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__1;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__2 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__3 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__4 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__5 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__6 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Term_instMonadTermElabM___lam__1___boxed, .m_arity = 11, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__7 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7___closed__0 = (const lean_object*)&l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 165, .m_capacity = 165, .m_length = 164, .m_data = " is part of the experimental intrinsic verification syntax; `set_option experimental.intrinsic true` acknowledges its experimental status and silences this warning."};
static const lean_object* l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__0 = (const lean_object*)&l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Loop"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__0 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(244, 180, 170, 243, 159, 48, 205, 98)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__1 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 132, .m_capacity = 132, .m_length = 131, .m_data = "A `for` loop terminates with the collection it iterates; `decreasing` states the termination measure of a `repeat` or `while` loop."};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__2 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoFor___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoFor___closed__3;
static const lean_array_object l_Lean_Elab_Do_elabDoFor___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__4 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__4_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ForIn"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__5 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__5_value),LEAN_SCALAR_PTR_LITERAL(223, 152, 230, 155, 97, 233, 45, 158)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__6 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__6_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "forIn"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__7 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__5_value),LEAN_SCALAR_PTR_LITERAL(223, 152, 230, 155, 97, 233, 45, 158)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__7_value),LEAN_SCALAR_PTR_LITERAL(9, 12, 142, 239, 44, 138, 10, 93)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__8 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___lam__11___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 217, 109, 94, 255, 55, 82, 109)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__9 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__9_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "d"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__10 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__10_value),LEAN_SCALAR_PTR_LITERAL(48, 234, 148, 175, 115, 149, 2, 231)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__11 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__11_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ForIn'"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__12 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__12_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__12_value),LEAN_SCALAR_PTR_LITERAL(75, 251, 229, 162, 252, 35, 196, 120)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__13 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__13_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "forIn'"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__14 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__12_value),LEAN_SCALAR_PTR_LITERAL(75, 251, 229, 162, 252, 35, 196, 120)}};
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__15_value_aux_0),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__14_value),LEAN_SCALAR_PTR_LITERAL(10, 254, 232, 131, 195, 189, 138, 93)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__15 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__15_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "α"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__16 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__16_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__16_value),LEAN_SCALAR_PTR_LITERAL(102, 24, 27, 80, 217, 159, 184, 13)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__17 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__17_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 1, .m_data = "ρ"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__18 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__18_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__18_value),LEAN_SCALAR_PTR_LITERAL(148, 87, 172, 24, 54, 35, 28, 246)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__19 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__19_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "__r"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__20 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__20_value;
static const lean_ctor_object l_Lean_Elab_Do_elabDoFor___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__20_value),LEAN_SCALAR_PTR_LITERAL(38, 26, 183, 93, 43, 136, 227, 87)}};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__21 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__21_value;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "`decreasing` clause"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__22 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__22_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoFor___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoFor___closed__23;
static const lean_string_object l_Lean_Elab_Do_elabDoFor___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "`invariant` clause"};
static const lean_object* l_Lean_Elab_Do_elabDoFor___closed__24 = (const lean_object*)&l_Lean_Elab_Do_elabDoFor___closed__24_value;
static lean_once_cell_t l_Lean_Elab_Do_elabDoFor___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_elabDoFor___closed__25;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabDoFor"};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__67_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 135, 12, 29, 130, 81, 226, 183)}};
static const lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1(lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v_macroScope_6_; lean_object* v_traceMsgs_7_; lean_object* v_expandedMacroDecls_8_; lean_object* v___x_10_; uint8_t v_isShared_11_; uint8_t v_isSharedCheck_21_; 
v_macroScope_6_ = lean_ctor_get(v___y_5_, 0);
v_traceMsgs_7_ = lean_ctor_get(v___y_5_, 1);
v_expandedMacroDecls_8_ = lean_ctor_get(v___y_5_, 2);
v_isSharedCheck_21_ = !lean_is_exclusive(v___y_5_);
if (v_isSharedCheck_21_ == 0)
{
v___x_10_ = v___y_5_;
v_isShared_11_ = v_isSharedCheck_21_;
goto v_resetjp_9_;
}
else
{
lean_inc(v_expandedMacroDecls_8_);
lean_inc(v_traceMsgs_7_);
lean_inc(v_macroScope_6_);
lean_dec(v___y_5_);
v___x_10_ = lean_box(0);
v_isShared_11_ = v_isSharedCheck_21_;
goto v_resetjp_9_;
}
v_resetjp_9_:
{
lean_object* v_quotContext_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_17_; 
v_quotContext_12_ = lean_ctor_get(v___y_4_, 1);
v___x_13_ = ((lean_object*)(l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___closed__1));
v___x_14_ = lean_unsigned_to_nat(1u);
v___x_15_ = lean_nat_add(v_macroScope_6_, v___x_14_);
if (v_isShared_11_ == 0)
{
lean_ctor_set(v___x_10_, 0, v___x_15_);
v___x_17_ = v___x_10_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_20_; 
v_reuseFailAlloc_20_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_20_, 0, v___x_15_);
lean_ctor_set(v_reuseFailAlloc_20_, 1, v_traceMsgs_7_);
lean_ctor_set(v_reuseFailAlloc_20_, 2, v_expandedMacroDecls_8_);
v___x_17_ = v_reuseFailAlloc_20_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
lean_inc(v_quotContext_12_);
v___x_18_ = l_Lean_addMacroScope(v_quotContext_12_, v___x_13_, v_macroScope_6_);
v___x_19_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___x_17_);
return v___x_19_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1___boxed(lean_object* v___y_22_, lean_object* v___y_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1(v___y_22_, v___y_23_);
lean_dec_ref(v___y_22_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(lean_object* v_ref_25_, uint8_t v_canonical_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v___x_29_; lean_object* v_a_30_; lean_object* v_a_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_39_; 
v___x_29_ = l_Lean_Elab_Term_mkFreshBinderName___at___00Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1_spec__1(v___y_27_, v___y_28_);
v_a_30_ = lean_ctor_get(v___x_29_, 0);
v_a_31_ = lean_ctor_get(v___x_29_, 1);
v_isSharedCheck_39_ = !lean_is_exclusive(v___x_29_);
if (v_isSharedCheck_39_ == 0)
{
v___x_33_ = v___x_29_;
v_isShared_34_ = v_isSharedCheck_39_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_a_31_);
lean_inc(v_a_30_);
lean_dec(v___x_29_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_39_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___x_35_; lean_object* v___x_37_; 
v___x_35_ = l_Lean_mkIdentFrom(v_ref_25_, v_a_30_, v_canonical_26_);
if (v_isShared_34_ == 0)
{
lean_ctor_set(v___x_33_, 0, v___x_35_);
v___x_37_ = v___x_33_;
goto v_reusejp_36_;
}
else
{
lean_object* v_reuseFailAlloc_38_; 
v_reuseFailAlloc_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_38_, 0, v___x_35_);
lean_ctor_set(v_reuseFailAlloc_38_, 1, v_a_31_);
v___x_37_ = v_reuseFailAlloc_38_;
goto v_reusejp_36_;
}
v_reusejp_36_:
{
return v___x_37_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1___boxed(lean_object* v_ref_40_, lean_object* v_canonical_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
uint8_t v_canonical_boxed_44_; lean_object* v_res_45_; 
v_canonical_boxed_44_ = lean_unbox(v_canonical_41_);
v_res_45_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v_ref_40_, v_canonical_boxed_44_, v___y_42_, v___y_43_);
lean_dec_ref(v___y_42_);
lean_dec(v_ref_40_);
return v_res_45_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__3));
v___x_51_ = l_String_toRawSubstring_x27(v___x_50_);
return v___x_51_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23(void){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_Array_mkArray0___redArg();
return v___x_81_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33(void){
_start:
{
lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_91_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__32));
v___x_92_ = l_String_toRawSubstring_x27(v___x_91_);
return v___x_92_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__43));
v___x_111_ = l_String_toRawSubstring_x27(v___x_110_);
return v___x_111_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__53));
v___x_129_ = l_String_toRawSubstring_x27(v___x_128_);
return v___x_129_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65(void){
_start:
{
lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_148_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__64));
v___x_149_ = l_String_toRawSubstring_x27(v___x_148_);
return v___x_149_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70(void){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__69));
v___x_155_ = l_String_toRawSubstring_x27(v___x_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1(lean_object* v___x_164_, lean_object* v___x_165_, lean_object* v___x_166_, uint8_t v___x_167_, lean_object* v___x_168_, lean_object* v___x_169_, lean_object* v___x_170_, lean_object* v___f_171_, lean_object* v_fst_172_, lean_object* v___x_173_, lean_object* v_snd_174_, lean_object* v_x_175_, lean_object* v_h_x3f_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___y_182_; 
v___x_179_ = l_Lean_Syntax_getArg(v___x_164_, v___x_165_);
v___x_180_ = l_Lean_Syntax_getArg(v___x_164_, v___x_166_);
if (lean_obj_tag(v_h_x3f_176_) == 1)
{
lean_object* v_val_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v_val_400_ = lean_ctor_get(v_h_x3f_176_, 0);
v___x_401_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__77));
v___x_402_ = l_Lean_Macro_throwErrorAt___redArg(v_val_400_, v___x_401_, v___y_177_, v___y_178_);
if (lean_ptr_tag(v___x_402_) == 0)
{
lean_object* v_a_403_; 
v_a_403_ = lean_ctor_get(v___x_402_, 1);
lean_inc(v_a_403_);
lean_dec_ref_known(v___x_402_, 2);
v___y_182_ = v_a_403_;
goto v___jp_181_;
}
else
{
lean_object* v_a_404_; lean_object* v_a_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_412_; 
lean_dec(v___x_180_);
lean_dec(v___x_179_);
lean_dec(v_snd_174_);
lean_dec_ref(v___x_173_);
lean_dec(v_fst_172_);
lean_dec_ref(v___f_171_);
lean_dec_ref(v___x_170_);
lean_dec_ref(v___x_169_);
lean_dec_ref(v___x_168_);
v_a_404_ = lean_ctor_get(v___x_402_, 0);
v_a_405_ = lean_ctor_get(v___x_402_, 1);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_412_ == 0)
{
v___x_407_ = v___x_402_;
v_isShared_408_ = v_isSharedCheck_412_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_a_405_);
lean_inc(v_a_404_);
lean_dec(v___x_402_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_412_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___x_410_; 
if (v_isShared_408_ == 0)
{
v___x_410_ = v___x_407_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_a_404_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_a_405_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
return v___x_410_;
}
}
}
}
else
{
v___y_182_ = v___y_178_;
goto v___jp_181_;
}
v___jp_181_:
{
lean_object* v_quotContext_183_; lean_object* v_currMacroScope_184_; lean_object* v_ref_185_; lean_object* v_ref_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v_macroScope_208_; lean_object* v_traceMsgs_209_; lean_object* v_expandedMacroDecls_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_399_; 
v_quotContext_183_ = lean_ctor_get(v___y_177_, 1);
v_currMacroScope_184_ = lean_ctor_get(v___y_177_, 2);
v_ref_185_ = lean_ctor_get(v___y_177_, 5);
v_ref_186_ = l_Lean_replaceRef(v___x_180_, v_ref_185_);
v___x_187_ = l_Lean_SourceInfo_fromRef(v_ref_186_, v___x_167_);
lean_dec(v_ref_186_);
v___x_188_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__0));
lean_inc_ref_n(v___x_170_, 3);
lean_inc_ref_n(v___x_169_, 3);
lean_inc_ref_n(v___x_168_, 3);
v___x_189_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_188_);
v___x_190_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__1));
v___x_191_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_190_);
v___x_192_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__2));
lean_inc_n(v___x_187_, 6);
v___x_193_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_193_, 0, v___x_187_);
lean_ctor_set(v___x_193_, 1, v___x_192_);
v___x_194_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4);
v___x_195_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__7));
lean_inc(v_currMacroScope_184_);
lean_inc(v_quotContext_183_);
v___x_196_ = l_Lean_addMacroScope(v_quotContext_183_, v___x_195_, v_currMacroScope_184_);
v___x_197_ = lean_box(0);
v___x_198_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__11));
v___x_199_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_199_, 0, v___x_187_);
lean_ctor_set(v___x_199_, 1, v___x_194_);
lean_ctor_set(v___x_199_, 2, v___x_196_);
lean_ctor_set(v___x_199_, 3, v___x_198_);
lean_inc(v___x_191_);
v___x_200_ = l_Lean_Syntax_node2(v___x_187_, v___x_191_, v___x_193_, v___x_199_);
v___x_201_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_202_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__14));
v___x_203_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_202_);
v___x_204_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15));
v___x_205_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_187_);
lean_ctor_set(v___x_205_, 1, v___x_204_);
lean_inc(v___x_203_);
v___x_206_ = l_Lean_Syntax_node1(v___x_187_, v___x_203_, v___x_205_);
lean_inc(v___x_180_);
lean_inc_n(v___x_206_, 2);
v___x_207_ = l_Lean_Syntax_node4(v___x_187_, v___x_201_, v___x_206_, v___x_206_, v___x_206_, v___x_180_);
v_macroScope_208_ = lean_ctor_get(v___y_182_, 0);
v_traceMsgs_209_ = lean_ctor_get(v___y_182_, 1);
v_expandedMacroDecls_210_ = lean_ctor_get(v___y_182_, 2);
v_isSharedCheck_399_ = !lean_is_exclusive(v___y_182_);
if (v_isSharedCheck_399_ == 0)
{
v___x_212_ = v___y_182_;
v_isShared_213_ = v_isSharedCheck_399_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_expandedMacroDecls_210_);
lean_inc(v_traceMsgs_209_);
lean_inc(v_macroScope_208_);
lean_dec(v___y_182_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_399_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_216_; 
v___x_214_ = lean_nat_add(v_macroScope_208_, v___x_165_);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 0, v___x_214_);
v___x_216_ = v___x_212_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v_traceMsgs_209_);
lean_ctor_set(v_reuseFailAlloc_398_, 2, v_expandedMacroDecls_210_);
v___x_216_ = v_reuseFailAlloc_398_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
lean_object* v___x_217_; 
lean_inc_ref(v___f_171_);
lean_inc_ref(v___y_177_);
lean_inc(v_ref_185_);
v___x_217_ = lean_apply_3(v___f_171_, v_ref_185_, v___y_177_, v___x_216_);
if (lean_ptr_tag(v___x_217_) == 0)
{
lean_object* v_a_218_; lean_object* v_a_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v_a_218_ = lean_ctor_get(v___x_217_, 0);
lean_inc_n(v_a_218_, 9);
v_a_219_ = lean_ctor_get(v___x_217_, 1);
lean_inc(v_a_219_);
lean_dec_ref_known(v___x_217_, 2);
lean_inc(v___x_189_);
v___x_220_ = l_Lean_Syntax_node2(v___x_187_, v___x_189_, v___x_200_, v___x_207_);
v___x_221_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__17));
lean_inc(v_quotContext_183_);
v___x_222_ = l_Lean_addMacroScope(v_quotContext_183_, v___x_221_, v_macroScope_208_);
v___x_223_ = l_Lean_mkIdentFrom(v___x_180_, v___x_222_, v___x_167_);
lean_dec(v___x_180_);
v___x_224_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__18));
lean_inc_ref_n(v___x_170_, 6);
lean_inc_ref_n(v___x_169_, 6);
lean_inc_ref_n(v___x_168_, 6);
v___x_225_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_224_);
v___x_226_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__19));
v___x_227_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_226_);
v___x_228_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__20));
v___x_229_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_229_, 0, v_a_218_);
lean_ctor_set(v___x_229_, 1, v___x_228_);
v___x_230_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__21));
v___x_231_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_231_, 0, v_a_218_);
lean_ctor_set(v___x_231_, 1, v___x_230_);
v___x_232_ = l_Lean_Syntax_node1(v_a_218_, v___x_201_, v___x_231_);
v___x_233_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__22));
v___x_234_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_233_);
v___x_235_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_236_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_236_, 0, v_a_218_);
lean_ctor_set(v___x_236_, 1, v___x_201_);
lean_ctor_set(v___x_236_, 2, v___x_235_);
lean_inc_ref_n(v___x_236_, 3);
v___x_237_ = l_Lean_Syntax_node1(v_a_218_, v___x_234_, v___x_236_);
v___x_238_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__24));
v___x_239_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_238_);
v___x_240_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__25));
v___x_241_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_240_);
v___x_242_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__26));
v___x_243_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_242_);
lean_inc(v___x_223_);
lean_inc(v___x_243_);
v___x_244_ = l_Lean_Syntax_node1(v_a_218_, v___x_243_, v___x_223_);
v___x_245_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__27));
v___x_246_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_246_, 0, v_a_218_);
lean_ctor_set(v___x_246_, 1, v___x_245_);
v___x_247_ = l_Lean_Syntax_node5(v_a_218_, v___x_241_, v___x_244_, v___x_236_, v___x_236_, v___x_246_, v___x_220_);
lean_inc_ref(v___y_177_);
lean_inc(v_ref_185_);
v___x_248_ = lean_apply_3(v___f_171_, v_ref_185_, v___y_177_, v_a_219_);
if (lean_ptr_tag(v___x_248_) == 0)
{
lean_object* v_a_249_; lean_object* v_a_250_; lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_379_; 
v_a_249_ = lean_ctor_get(v___x_248_, 0);
v_a_250_ = lean_ctor_get(v___x_248_, 1);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_248_);
if (v_isSharedCheck_379_ == 0)
{
v___x_252_ = v___x_248_;
v_isShared_253_ = v_isSharedCheck_379_;
goto v_resetjp_251_;
}
else
{
lean_inc(v_a_250_);
lean_inc(v_a_249_);
lean_dec(v___x_248_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_379_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_377_; 
lean_inc_n(v_a_218_, 2);
v___x_254_ = l_Lean_Syntax_node1(v_a_218_, v___x_239_, v___x_247_);
v___x_255_ = l_Lean_Syntax_node4(v_a_218_, v___x_227_, v___x_229_, v___x_232_, v___x_237_, v___x_254_);
lean_inc_n(v___x_225_, 4);
v___x_256_ = l_Lean_Syntax_node2(v_a_218_, v___x_225_, v___x_255_, v___x_236_);
v___x_257_ = lean_array_push(v_fst_172_, v___x_256_);
v___x_258_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__28));
lean_inc_ref_n(v___x_170_, 11);
lean_inc_ref_n(v___x_169_, 11);
lean_inc_ref_n(v___x_168_, 13);
v___x_259_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_258_);
v___x_260_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__29));
v___x_261_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_260_);
v___x_262_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30));
lean_inc_n(v_a_249_, 54);
v___x_263_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_263_, 0, v_a_249_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
v___x_264_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_264_, 0, v_a_249_);
lean_ctor_set(v___x_264_, 1, v___x_201_);
lean_ctor_set(v___x_264_, 2, v___x_235_);
v___x_265_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__31));
v___x_266_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_265_);
v___x_267_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_267_, 0, v_a_249_);
lean_ctor_set(v___x_267_, 1, v___x_192_);
v___x_268_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33);
v___x_269_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36));
lean_inc_n(v_currMacroScope_184_, 5);
lean_inc_n(v_quotContext_183_, 5);
v___x_270_ = l_Lean_addMacroScope(v_quotContext_183_, v___x_269_, v_currMacroScope_184_);
v___x_271_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__38));
v___x_272_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_272_, 0, v_a_249_);
lean_ctor_set(v___x_272_, 1, v___x_268_);
lean_ctor_set(v___x_272_, 2, v___x_270_);
lean_ctor_set(v___x_272_, 3, v___x_271_);
v___x_273_ = l_Lean_Syntax_node2(v_a_249_, v___x_191_, v___x_267_, v___x_272_);
v___x_274_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_274_, 0, v_a_249_);
lean_ctor_set(v___x_274_, 1, v___x_204_);
v___x_275_ = l_Lean_Syntax_node1(v_a_249_, v___x_203_, v___x_274_);
lean_inc(v___x_223_);
lean_inc_n(v___x_275_, 2);
v___x_276_ = l_Lean_Syntax_node4(v_a_249_, v___x_201_, v___x_275_, v___x_275_, v___x_275_, v___x_223_);
lean_inc(v___x_189_);
v___x_277_ = l_Lean_Syntax_node2(v_a_249_, v___x_189_, v___x_273_, v___x_276_);
lean_inc_ref_n(v___x_264_, 9);
v___x_278_ = l_Lean_Syntax_node2(v_a_249_, v___x_266_, v___x_264_, v___x_277_);
v___x_279_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_278_);
v___x_280_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39));
v___x_281_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_281_, 0, v_a_249_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
v___x_282_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__40));
v___x_283_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_282_);
v___x_284_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__41));
v___x_285_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_284_);
v___x_286_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42));
v___x_287_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_287_, 0, v_a_249_);
lean_ctor_set(v___x_287_, 1, v___x_286_);
v___x_288_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44);
v___x_289_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__45));
v___x_290_ = l_Lean_addMacroScope(v_quotContext_183_, v___x_289_, v_currMacroScope_184_);
v___x_291_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__49));
v___x_292_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_292_, 0, v_a_249_);
lean_ctor_set(v___x_292_, 1, v___x_288_);
lean_ctor_set(v___x_292_, 2, v___x_290_);
lean_ctor_set(v___x_292_, 3, v___x_291_);
v___x_293_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_292_);
v___x_294_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_293_);
v___x_295_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_296_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_296_, 0, v_a_249_);
lean_ctor_set(v___x_296_, 1, v___x_295_);
v___x_297_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__51));
v___x_298_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_297_);
v___x_299_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__52));
v___x_300_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_300_, 0, v_a_249_);
lean_ctor_set(v___x_300_, 1, v___x_299_);
v___x_301_ = l_Lean_Syntax_node1(v_a_249_, v___x_298_, v___x_300_);
v___x_302_ = l_Lean_Syntax_node2(v_a_249_, v___x_225_, v___x_301_, v___x_264_);
v___x_303_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_302_);
lean_inc_n(v___x_259_, 2);
v___x_304_ = l_Lean_Syntax_node1(v_a_249_, v___x_259_, v___x_303_);
lean_inc_ref(v___x_296_);
lean_inc_ref(v___x_287_);
lean_inc(v___x_285_);
v___x_305_ = l_Lean_Syntax_node4(v_a_249_, v___x_285_, v___x_287_, v___x_294_, v___x_296_, v___x_304_);
v___x_306_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54);
v___x_307_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__55));
v___x_308_ = l_Lean_addMacroScope(v_quotContext_183_, v___x_307_, v_currMacroScope_184_);
v___x_309_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__58));
v___x_310_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_310_, 0, v_a_249_);
lean_ctor_set(v___x_310_, 1, v___x_306_);
lean_ctor_set(v___x_310_, 2, v___x_308_);
lean_ctor_set(v___x_310_, 3, v___x_309_);
v___x_311_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__59));
v___x_312_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_311_);
v___x_313_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__60));
v___x_314_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_313_);
v___x_315_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__61));
v___x_316_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_316_, 0, v_a_249_);
lean_ctor_set(v___x_316_, 1, v___x_315_);
v___x_317_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__63));
v___x_318_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65);
v___x_319_ = lean_box(0);
v___x_320_ = l_Lean_addMacroScope(v_quotContext_183_, v___x_319_, v_currMacroScope_184_);
v___x_321_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66));
v___x_322_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__67));
v___x_323_ = l_Lean_Name_mkStr3(v___x_168_, v___x_321_, v___x_322_);
v___x_324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
v___x_325_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__68));
v___x_326_ = l_Lean_Name_mkStr2(v___x_168_, v___x_325_);
v___x_327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_327_, 0, v___x_326_);
v___x_328_ = l_Lean_Name_mkStr3(v___x_168_, v___x_169_, v___x_170_);
v___x_329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
v___x_330_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
lean_ctor_set(v___x_330_, 1, v___x_197_);
v___x_331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_331_, 0, v___x_327_);
lean_ctor_set(v___x_331_, 1, v___x_330_);
v___x_332_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_324_);
lean_ctor_set(v___x_332_, 1, v___x_331_);
v___x_333_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_333_, 0, v_a_249_);
lean_ctor_set(v___x_333_, 1, v___x_318_);
lean_ctor_set(v___x_333_, 2, v___x_320_);
lean_ctor_set(v___x_333_, 3, v___x_332_);
v___x_334_ = l_Lean_Syntax_node1(v_a_249_, v___x_317_, v___x_333_);
v___x_335_ = l_Lean_Syntax_node2(v_a_249_, v___x_314_, v___x_316_, v___x_334_);
v___x_336_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_336_, 0, v_a_249_);
lean_ctor_set(v___x_336_, 1, v___x_173_);
v___x_337_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70);
v___x_338_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__71));
v___x_339_ = l_Lean_addMacroScope(v_quotContext_183_, v___x_338_, v_currMacroScope_184_);
v___x_340_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_340_, 0, v_a_249_);
lean_ctor_set(v___x_340_, 1, v___x_337_);
lean_ctor_set(v___x_340_, 2, v___x_339_);
lean_ctor_set(v___x_340_, 3, v___x_197_);
lean_inc_ref(v___x_340_);
v___x_341_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_340_);
v___x_342_ = l_Lean_Syntax_node3(v_a_249_, v___x_201_, v___x_179_, v___x_336_, v___x_341_);
v___x_343_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__72));
v___x_344_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_344_, 0, v_a_249_);
lean_ctor_set(v___x_344_, 1, v___x_343_);
v___x_345_ = l_Lean_Syntax_node3(v_a_249_, v___x_312_, v___x_335_, v___x_342_, v___x_344_);
v___x_346_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_345_);
v___x_347_ = l_Lean_Syntax_node2(v_a_249_, v___x_189_, v___x_310_, v___x_346_);
v___x_348_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_347_);
v___x_349_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_348_);
v___x_350_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__73));
v___x_351_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_350_);
v___x_352_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__74));
v___x_353_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_352_);
v___x_354_ = l_Lean_Syntax_node1(v_a_249_, v___x_243_, v___x_223_);
v___x_355_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_355_, 0, v_a_249_);
lean_ctor_set(v___x_355_, 1, v___x_245_);
v___x_356_ = l_Lean_Syntax_node5(v_a_249_, v___x_353_, v___x_354_, v___x_264_, v___x_264_, v___x_355_, v___x_340_);
v___x_357_ = l_Lean_Syntax_node1(v_a_249_, v___x_351_, v___x_356_);
v___x_358_ = l_Lean_Syntax_node2(v_a_249_, v___x_225_, v___x_357_, v___x_264_);
v___x_359_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__75));
v___x_360_ = l_Lean_Name_mkStr4(v___x_168_, v___x_169_, v___x_170_, v___x_359_);
v___x_361_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76));
v___x_362_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_362_, 0, v_a_249_);
lean_ctor_set(v___x_362_, 1, v___x_361_);
v___x_363_ = l_Lean_Syntax_node2(v_a_249_, v___x_360_, v___x_362_, v_snd_174_);
v___x_364_ = l_Lean_Syntax_node2(v_a_249_, v___x_225_, v___x_363_, v___x_264_);
v___x_365_ = l_Lean_Syntax_node2(v_a_249_, v___x_201_, v___x_358_, v___x_364_);
v___x_366_ = l_Lean_Syntax_node1(v_a_249_, v___x_259_, v___x_365_);
v___x_367_ = l_Lean_Syntax_node4(v_a_249_, v___x_285_, v___x_287_, v___x_349_, v___x_296_, v___x_366_);
v___x_368_ = l_Lean_Syntax_node2(v_a_249_, v___x_201_, v___x_305_, v___x_367_);
v___x_369_ = l_Lean_Syntax_node1(v_a_249_, v___x_283_, v___x_368_);
v___x_370_ = l_Lean_Syntax_node7(v_a_249_, v___x_261_, v___x_263_, v___x_264_, v___x_264_, v___x_264_, v___x_279_, v___x_281_, v___x_369_);
v___x_371_ = l_Lean_Syntax_node2(v_a_249_, v___x_225_, v___x_370_, v___x_264_);
v___x_372_ = l_Lean_Syntax_node1(v_a_249_, v___x_201_, v___x_371_);
v___x_373_ = l_Lean_Syntax_node1(v_a_249_, v___x_259_, v___x_372_);
v___x_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_374_, 0, v___x_257_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
v___x_375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 0, v___x_375_);
v___x_377_ = v___x_252_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_375_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_a_250_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
}
else
{
lean_object* v_a_380_; lean_object* v_a_381_; lean_object* v___x_383_; uint8_t v_isShared_384_; uint8_t v_isSharedCheck_388_; 
lean_dec(v___x_247_);
lean_dec(v___x_243_);
lean_dec(v___x_239_);
lean_dec(v___x_237_);
lean_dec_ref_known(v___x_236_, 3);
lean_dec(v___x_232_);
lean_dec_ref_known(v___x_229_, 2);
lean_dec(v___x_227_);
lean_dec(v___x_225_);
lean_dec(v___x_223_);
lean_dec(v_a_218_);
lean_dec(v___x_203_);
lean_dec(v___x_191_);
lean_dec(v___x_189_);
lean_dec(v___x_179_);
lean_dec(v_snd_174_);
lean_dec_ref(v___x_173_);
lean_dec(v_fst_172_);
lean_dec_ref(v___x_170_);
lean_dec_ref(v___x_169_);
lean_dec_ref(v___x_168_);
v_a_380_ = lean_ctor_get(v___x_248_, 0);
v_a_381_ = lean_ctor_get(v___x_248_, 1);
v_isSharedCheck_388_ = !lean_is_exclusive(v___x_248_);
if (v_isSharedCheck_388_ == 0)
{
v___x_383_ = v___x_248_;
v_isShared_384_ = v_isSharedCheck_388_;
goto v_resetjp_382_;
}
else
{
lean_inc(v_a_381_);
lean_inc(v_a_380_);
lean_dec(v___x_248_);
v___x_383_ = lean_box(0);
v_isShared_384_ = v_isSharedCheck_388_;
goto v_resetjp_382_;
}
v_resetjp_382_:
{
lean_object* v___x_386_; 
if (v_isShared_384_ == 0)
{
v___x_386_ = v___x_383_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v_a_380_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v_a_381_);
v___x_386_ = v_reuseFailAlloc_387_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
return v___x_386_;
}
}
}
}
else
{
lean_object* v_a_389_; lean_object* v_a_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_397_; 
lean_dec(v_macroScope_208_);
lean_dec(v___x_207_);
lean_dec(v___x_203_);
lean_dec(v___x_200_);
lean_dec(v___x_191_);
lean_dec(v___x_189_);
lean_dec(v___x_187_);
lean_dec(v___x_180_);
lean_dec(v___x_179_);
lean_dec(v_snd_174_);
lean_dec_ref(v___x_173_);
lean_dec(v_fst_172_);
lean_dec_ref(v___f_171_);
lean_dec_ref(v___x_170_);
lean_dec_ref(v___x_169_);
lean_dec_ref(v___x_168_);
v_a_389_ = lean_ctor_get(v___x_217_, 0);
v_a_390_ = lean_ctor_get(v___x_217_, 1);
v_isSharedCheck_397_ = !lean_is_exclusive(v___x_217_);
if (v_isSharedCheck_397_ == 0)
{
v___x_392_ = v___x_217_;
v_isShared_393_ = v_isSharedCheck_397_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_a_390_);
lean_inc(v_a_389_);
lean_dec(v___x_217_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_397_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_395_; 
if (v_isShared_393_ == 0)
{
v___x_395_ = v___x_392_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_396_; 
v_reuseFailAlloc_396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_396_, 0, v_a_389_);
lean_ctor_set(v_reuseFailAlloc_396_, 1, v_a_390_);
v___x_395_ = v_reuseFailAlloc_396_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
return v___x_395_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___boxed(lean_object* v___x_413_, lean_object* v___x_414_, lean_object* v___x_415_, lean_object* v___x_416_, lean_object* v___x_417_, lean_object* v___x_418_, lean_object* v___x_419_, lean_object* v___f_420_, lean_object* v_fst_421_, lean_object* v___x_422_, lean_object* v_snd_423_, lean_object* v_x_424_, lean_object* v_h_x3f_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
uint8_t v___x_104138__boxed_428_; lean_object* v_res_429_; 
v___x_104138__boxed_428_ = lean_unbox(v___x_416_);
v_res_429_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1(v___x_413_, v___x_414_, v___x_415_, v___x_104138__boxed_428_, v___x_417_, v___x_418_, v___x_419_, v___f_420_, v_fst_421_, v___x_422_, v_snd_423_, v_x_424_, v_h_x3f_425_, v___y_426_, v___y_427_);
lean_dec_ref(v___y_426_);
lean_dec(v_h_x3f_425_);
lean_dec(v___x_415_);
lean_dec(v___x_414_);
lean_dec(v___x_413_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__0(uint8_t v___x_430_, lean_object* v_____do__lift_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_434_ = l_Lean_SourceInfo_fromRef(v_____do__lift_431_, v___x_430_);
v___x_435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_435_, 0, v___x_434_);
lean_ctor_set(v___x_435_, 1, v___y_433_);
return v___x_435_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__0___boxed(lean_object* v___x_436_, lean_object* v_____do__lift_437_, lean_object* v___y_438_, lean_object* v___y_439_){
_start:
{
uint8_t v___x_104744__boxed_440_; lean_object* v_res_441_; 
v___x_104744__boxed_440_ = lean_unbox(v___x_436_);
v_res_441_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__0(v___x_104744__boxed_440_, v_____do__lift_437_, v___y_438_, v___y_439_);
lean_dec_ref(v___y_438_);
lean_dec(v_____do__lift_437_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg(uint8_t v___x_452_, lean_object* v_a_453_, lean_object* v_b_454_, lean_object* v___y_455_, lean_object* v___y_456_){
_start:
{
lean_object* v_array_457_; lean_object* v_start_458_; lean_object* v_stop_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_553_; 
v_array_457_ = lean_ctor_get(v_a_453_, 0);
v_start_458_ = lean_ctor_get(v_a_453_, 1);
v_stop_459_ = lean_ctor_get(v_a_453_, 2);
v_isSharedCheck_553_ = !lean_is_exclusive(v_a_453_);
if (v_isSharedCheck_553_ == 0)
{
v___x_461_ = v_a_453_;
v_isShared_462_ = v_isSharedCheck_553_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_stop_459_);
lean_inc(v_start_458_);
lean_inc(v_array_457_);
lean_dec(v_a_453_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_553_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
uint8_t v___x_463_; 
v___x_463_ = lean_nat_dec_lt(v_start_458_, v_stop_459_);
if (v___x_463_ == 0)
{
lean_object* v___x_464_; 
lean_del_object(v___x_461_);
lean_dec(v_stop_459_);
lean_dec(v_start_458_);
lean_dec_ref(v_array_457_);
v___x_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_464_, 0, v_b_454_);
lean_ctor_set(v___x_464_, 1, v___y_456_);
return v___x_464_;
}
else
{
lean_object* v_fst_465_; lean_object* v_snd_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_552_; 
v_fst_465_ = lean_ctor_get(v_b_454_, 0);
v_snd_466_ = lean_ctor_get(v_b_454_, 1);
v_isSharedCheck_552_ = !lean_is_exclusive(v_b_454_);
if (v_isSharedCheck_552_ == 0)
{
v___x_468_ = v_b_454_;
v_isShared_469_ = v_isSharedCheck_552_;
goto v_resetjp_467_;
}
else
{
lean_inc(v_snd_466_);
lean_inc(v_fst_465_);
lean_dec(v_b_454_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_552_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_477_; 
v___x_470_ = lean_unsigned_to_nat(1u);
v___x_471_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0));
v___x_472_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1));
v___x_473_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2));
v___x_474_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4));
v___x_475_ = lean_nat_add(v_start_458_, v___x_470_);
lean_inc_ref(v_array_457_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 1, v___x_475_);
v___x_477_ = v___x_461_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_array_457_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v___x_475_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v_stop_459_);
v___x_477_ = v_reuseFailAlloc_551_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
lean_object* v___y_479_; lean_object* v___x_503_; uint8_t v___x_504_; 
v___x_503_ = lean_array_fget(v_array_457_, v_start_458_);
lean_dec(v_start_458_);
lean_dec_ref(v_array_457_);
lean_inc(v___x_503_);
v___x_504_ = l_Lean_Syntax_isOfKind(v___x_503_, v___x_474_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; 
lean_dec(v___x_503_);
v___x_505_ = l_Lean_Macro_throwUnsupported___redArg(v___y_456_);
if (lean_ptr_tag(v___x_505_) == 0)
{
lean_object* v_a_506_; lean_object* v___x_508_; 
v_a_506_ = lean_ctor_get(v___x_505_, 1);
lean_inc(v_a_506_);
lean_dec_ref_known(v___x_505_, 2);
if (v_isShared_469_ == 0)
{
v___x_508_ = v___x_468_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v_fst_465_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v_snd_466_);
v___x_508_ = v_reuseFailAlloc_510_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
v_a_453_ = v___x_477_;
v_b_454_ = v___x_508_;
v___y_456_ = v_a_506_;
goto _start;
}
}
else
{
lean_object* v_a_511_; lean_object* v_a_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_519_; 
lean_dec_ref(v___x_477_);
lean_del_object(v___x_468_);
lean_dec(v_snd_466_);
lean_dec(v_fst_465_);
v_a_511_ = lean_ctor_get(v___x_505_, 0);
v_a_512_ = lean_ctor_get(v___x_505_, 1);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_505_);
if (v_isSharedCheck_519_ == 0)
{
v___x_514_ = v___x_505_;
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_a_512_);
lean_inc(v_a_511_);
lean_dec(v___x_505_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
if (v_isShared_515_ == 0)
{
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_a_511_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_a_512_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
}
else
{
lean_object* v___x_520_; lean_object* v___f_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_520_ = lean_box(v___x_452_);
v___f_521_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_521_, 0, v___x_520_);
v___x_522_ = lean_unsigned_to_nat(3u);
v___x_523_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__5));
v___x_524_ = lean_unsigned_to_nat(0u);
v___x_525_ = l_Lean_Syntax_getArg(v___x_503_, v___x_524_);
v___x_526_ = l_Lean_Syntax_isNone(v___x_525_);
if (v___x_526_ == 0)
{
lean_object* v___x_527_; uint8_t v___x_528_; 
v___x_527_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_525_);
v___x_528_ = l_Lean_Syntax_matchesNull(v___x_525_, v___x_527_);
if (v___x_528_ == 0)
{
lean_object* v___x_529_; 
lean_dec(v___x_525_);
lean_dec_ref(v___f_521_);
lean_dec(v___x_503_);
v___x_529_ = l_Lean_Macro_throwUnsupported___redArg(v___y_456_);
if (lean_ptr_tag(v___x_529_) == 0)
{
lean_object* v_a_530_; lean_object* v___x_532_; 
v_a_530_ = lean_ctor_get(v___x_529_, 1);
lean_inc(v_a_530_);
lean_dec_ref_known(v___x_529_, 2);
if (v_isShared_469_ == 0)
{
v___x_532_ = v___x_468_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v_fst_465_);
lean_ctor_set(v_reuseFailAlloc_534_, 1, v_snd_466_);
v___x_532_ = v_reuseFailAlloc_534_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
v_a_453_ = v___x_477_;
v_b_454_ = v___x_532_;
v___y_456_ = v_a_530_;
goto _start;
}
}
else
{
lean_object* v_a_535_; lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_543_; 
lean_dec_ref(v___x_477_);
lean_del_object(v___x_468_);
lean_dec(v_snd_466_);
lean_dec(v_fst_465_);
v_a_535_ = lean_ctor_get(v___x_529_, 0);
v_a_536_ = lean_ctor_get(v___x_529_, 1);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_529_);
if (v_isSharedCheck_543_ == 0)
{
v___x_538_ = v___x_529_;
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_inc(v_a_535_);
lean_dec(v___x_529_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_541_; 
if (v_isShared_539_ == 0)
{
v___x_541_ = v___x_538_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_a_535_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_a_536_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
else
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
lean_del_object(v___x_468_);
v___x_544_ = l_Lean_Syntax_getArg(v___x_525_, v___x_524_);
lean_dec(v___x_525_);
v___x_545_ = lean_box(0);
v___x_546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_546_, 0, v___x_544_);
v___x_547_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1(v___x_503_, v___x_470_, v___x_522_, v___x_452_, v___x_471_, v___x_472_, v___x_473_, v___f_521_, v_fst_465_, v___x_523_, v_snd_466_, v___x_545_, v___x_546_, v___y_455_, v___y_456_);
lean_dec_ref_known(v___x_546_, 1);
lean_dec(v___x_503_);
v___y_479_ = v___x_547_;
goto v___jp_478_;
}
}
else
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
lean_dec(v___x_525_);
lean_del_object(v___x_468_);
v___x_548_ = lean_box(0);
v___x_549_ = lean_box(0);
v___x_550_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1(v___x_503_, v___x_470_, v___x_522_, v___x_452_, v___x_471_, v___x_472_, v___x_473_, v___f_521_, v_fst_465_, v___x_523_, v_snd_466_, v___x_548_, v___x_549_, v___y_455_, v___y_456_);
lean_dec(v___x_503_);
v___y_479_ = v___x_550_;
goto v___jp_478_;
}
}
v___jp_478_:
{
if (lean_ptr_tag(v___y_479_) == 0)
{
lean_object* v_a_480_; 
v_a_480_ = lean_ctor_get(v___y_479_, 0);
lean_inc(v_a_480_);
if (lean_obj_tag(v_a_480_) == 0)
{
lean_object* v_a_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_489_; 
lean_dec_ref(v___x_477_);
v_a_481_ = lean_ctor_get(v___y_479_, 1);
v_isSharedCheck_489_ = !lean_is_exclusive(v___y_479_);
if (v_isSharedCheck_489_ == 0)
{
lean_object* v_unused_490_; 
v_unused_490_ = lean_ctor_get(v___y_479_, 0);
lean_dec(v_unused_490_);
v___x_483_ = v___y_479_;
v_isShared_484_ = v_isSharedCheck_489_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_a_481_);
lean_dec(v___y_479_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_489_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v_a_485_; lean_object* v___x_487_; 
v_a_485_ = lean_ctor_get(v_a_480_, 0);
lean_inc(v_a_485_);
lean_dec_ref_known(v_a_480_, 1);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 0, v_a_485_);
v___x_487_ = v___x_483_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v_a_485_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v_a_481_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
else
{
lean_object* v_a_491_; lean_object* v_a_492_; 
v_a_491_ = lean_ctor_get(v___y_479_, 1);
lean_inc(v_a_491_);
lean_dec_ref_known(v___y_479_, 2);
v_a_492_ = lean_ctor_get(v_a_480_, 0);
lean_inc(v_a_492_);
lean_dec_ref_known(v_a_480_, 1);
v_a_453_ = v___x_477_;
v_b_454_ = v_a_492_;
v___y_456_ = v_a_491_;
goto _start;
}
}
else
{
lean_object* v_a_494_; lean_object* v_a_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_502_; 
lean_dec_ref(v___x_477_);
v_a_494_ = lean_ctor_get(v___y_479_, 0);
v_a_495_ = lean_ctor_get(v___y_479_, 1);
v_isSharedCheck_502_ = !lean_is_exclusive(v___y_479_);
if (v_isSharedCheck_502_ == 0)
{
v___x_497_ = v___y_479_;
v_isShared_498_ = v_isSharedCheck_502_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_a_495_);
lean_inc(v_a_494_);
lean_dec(v___y_479_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_502_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v___x_500_; 
if (v_isShared_498_ == 0)
{
v___x_500_ = v___x_497_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_a_494_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_a_495_);
v___x_500_ = v_reuseFailAlloc_501_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
return v___x_500_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___boxed(lean_object* v___x_554_, lean_object* v_a_555_, lean_object* v_b_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
uint8_t v___x_104780__boxed_559_; lean_object* v_res_560_; 
v___x_104780__boxed_559_ = lean_unbox(v___x_554_);
v_res_560_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg(v___x_104780__boxed_559_, v_a_555_, v_b_556_, v___y_557_, v___y_558_);
lean_dec_ref(v___y_557_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoFor(lean_object* v_stx_630_, lean_object* v_a_631_, lean_object* v_a_632_){
_start:
{
lean_object* v___x_633_; lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_662_; lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v___y_693_; lean_object* v___y_694_; lean_object* v___y_695_; lean_object* v___y_696_; lean_object* v___y_697_; lean_object* v___y_698_; lean_object* v___y_699_; lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v___y_718_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; uint8_t v___x_742_; 
v___x_633_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__1));
lean_inc(v_stx_630_);
v___x_742_ = l_Lean_Syntax_isOfKind(v_stx_630_, v___x_633_);
if (v___x_742_ == 0)
{
lean_object* v___x_743_; 
lean_dec(v_stx_630_);
v___x_743_ = l_Lean_Macro_throwUnsupported___redArg(v_a_632_);
return v___x_743_;
}
else
{
lean_object* v___x_744_; lean_object* v___y_746_; lean_object* v___y_747_; lean_object* v___y_748_; lean_object* v___y_749_; lean_object* v___y_750_; lean_object* v___y_751_; lean_object* v___y_752_; lean_object* v___y_753_; lean_object* v___y_754_; lean_object* v___y_755_; lean_object* v___y_756_; lean_object* v___y_763_; lean_object* v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v___y_770_; lean_object* v___y_771_; lean_object* v___y_772_; lean_object* v___y_773_; lean_object* v___y_780_; lean_object* v___y_781_; lean_object* v___y_782_; lean_object* v___y_783_; lean_object* v___y_784_; lean_object* v___y_785_; lean_object* v___y_786_; lean_object* v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v___y_802_; lean_object* v___y_803_; lean_object* v___y_804_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v___y_809_; lean_object* v___y_810_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_825_; lean_object* v___y_826_; lean_object* v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v_tk_837_; lean_object* v___x_838_; lean_object* v___x_839_; uint8_t v___x_840_; lean_object* v___y_842_; lean_object* v___y_843_; lean_object* v___y_844_; lean_object* v___y_845_; lean_object* v___y_846_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v_x_849_; lean_object* v_body_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v___y_896_; lean_object* v_h_x3f_897_; lean_object* v___y_898_; lean_object* v___y_899_; 
v___x_744_ = lean_unsigned_to_nat(0u);
v_tk_837_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_744_);
v___x_838_ = lean_unsigned_to_nat(1u);
v___x_839_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_838_);
lean_inc(v___x_839_);
v___x_840_ = l_Lean_Syntax_matchesNull(v___x_839_, v___x_838_);
if (v___x_840_ == 0)
{
lean_object* v___x_960_; lean_object* v___y_962_; lean_object* v___y_963_; lean_object* v___y_964_; lean_object* v___y_965_; lean_object* v___y_966_; lean_object* v___y_967_; lean_object* v___y_968_; lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v___y_982_; lean_object* v___y_983_; lean_object* v_dec_984_; lean_object* v___y_985_; lean_object* v___y_986_; lean_object* v_inv_1009_; lean_object* v___y_1010_; lean_object* v___y_1011_; lean_object* v___x_1023_; uint8_t v___x_1024_; 
v___x_960_ = lean_unsigned_to_nat(2u);
v___x_1023_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_960_);
v___x_1024_ = l_Lean_Syntax_isNone(v___x_1023_);
if (v___x_1024_ == 0)
{
uint8_t v___x_1025_; 
lean_inc(v___x_1023_);
v___x_1025_ = l_Lean_Syntax_matchesNull(v___x_1023_, v___x_838_);
if (v___x_1025_ == 0)
{
lean_object* v___x_1026_; 
lean_dec(v___x_1023_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1026_ = l_Lean_Macro_throwUnsupported___redArg(v_a_632_);
return v___x_1026_;
}
else
{
lean_object* v_inv_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; 
v_inv_1027_ = l_Lean_Syntax_getArg(v___x_1023_, v___x_744_);
lean_dec(v___x_1023_);
v___x_1028_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__19));
lean_inc(v_inv_1027_);
v___x_1029_ = l_Lean_Syntax_isOfKind(v_inv_1027_, v___x_1028_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; 
lean_dec(v_inv_1027_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1030_ = l_Lean_Macro_throwUnsupported___redArg(v_a_632_);
return v___x_1030_;
}
else
{
lean_object* v___x_1031_; 
v___x_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1031_, 0, v_inv_1027_);
v_inv_1009_ = v___x_1031_;
v___y_1010_ = v_a_631_;
v___y_1011_ = v_a_632_;
goto v___jp_1008_;
}
}
}
else
{
lean_object* v___x_1032_; 
lean_dec(v___x_1023_);
v___x_1032_ = lean_box(0);
v_inv_1009_ = v___x_1032_;
v___y_1010_ = v_a_631_;
v___y_1011_ = v_a_632_;
goto v___jp_1008_;
}
v___jp_961_:
{
lean_object* v___x_971_; uint8_t v___x_972_; 
v___x_971_ = lean_array_get(v___y_967_, v___y_966_, v___x_744_);
lean_inc(v___x_971_);
v___x_972_ = l_Lean_Syntax_isOfKind(v___x_971_, v___y_963_);
if (v___x_972_ == 0)
{
lean_object* v___x_973_; 
lean_dec(v___x_971_);
lean_dec(v___y_968_);
lean_dec_ref(v___y_966_);
lean_dec(v___y_965_);
lean_dec(v___y_964_);
lean_dec(v_tk_837_);
v___x_973_ = l_Lean_Macro_throwUnsupported___redArg(v___y_970_);
return v___x_973_;
}
else
{
lean_object* v___x_974_; uint8_t v___x_975_; 
v___x_974_ = l_Lean_Syntax_getArg(v___x_971_, v___x_744_);
v___x_975_ = l_Lean_Syntax_isNone(v___x_974_);
if (v___x_975_ == 0)
{
uint8_t v___x_976_; 
lean_inc(v___x_974_);
v___x_976_ = l_Lean_Syntax_matchesNull(v___x_974_, v___x_960_);
if (v___x_976_ == 0)
{
lean_object* v___x_977_; 
lean_dec(v___x_974_);
lean_dec(v___x_971_);
lean_dec(v___y_968_);
lean_dec_ref(v___y_966_);
lean_dec(v___y_965_);
lean_dec(v___y_964_);
lean_dec(v_tk_837_);
v___x_977_ = l_Lean_Macro_throwUnsupported___redArg(v___y_970_);
return v___x_977_;
}
else
{
lean_object* v_h_x3f_978_; lean_object* v___x_979_; 
v_h_x3f_978_ = l_Lean_Syntax_getArg(v___x_974_, v___x_744_);
lean_dec(v___x_974_);
v___x_979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_979_, 0, v_h_x3f_978_);
v___y_890_ = v___y_962_;
v___y_891_ = v___y_964_;
v___y_892_ = v___y_963_;
v___y_893_ = v___y_965_;
v___y_894_ = v___y_966_;
v___y_895_ = v___x_971_;
v___y_896_ = v___y_968_;
v_h_x3f_897_ = v___x_979_;
v___y_898_ = v___y_969_;
v___y_899_ = v___y_970_;
goto v___jp_889_;
}
}
else
{
lean_object* v___x_980_; 
lean_dec(v___x_974_);
v___x_980_ = lean_box(0);
v___y_890_ = v___y_962_;
v___y_891_ = v___y_964_;
v___y_892_ = v___y_963_;
v___y_893_ = v___y_965_;
v___y_894_ = v___y_966_;
v___y_895_ = v___x_971_;
v___y_896_ = v___y_968_;
v_h_x3f_897_ = v___x_980_;
v___y_898_ = v___y_969_;
v___y_899_ = v___y_970_;
goto v___jp_889_;
}
}
}
v___jp_981_:
{
lean_object* v___x_987_; lean_object* v_body_988_; lean_object* v___x_989_; lean_object* v_decls_990_; lean_object* v_decls_991_; lean_object* v___x_992_; 
v___x_987_ = lean_unsigned_to_nat(5u);
v_body_988_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_987_);
lean_dec(v_stx_630_);
v___x_989_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4));
v_decls_990_ = l_Lean_Syntax_getArgs(v___x_839_);
lean_dec(v___x_839_);
v_decls_991_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_decls_990_);
lean_dec_ref(v_decls_990_);
v___x_992_ = lean_box(0);
if (lean_obj_tag(v___y_983_) == 1)
{
lean_object* v_val_993_; lean_object* v___x_994_; uint8_t v___x_995_; 
v_val_993_ = lean_ctor_get(v___y_983_, 0);
v___x_994_ = lean_array_get_size(v_decls_991_);
v___x_995_ = lean_nat_dec_lt(v___x_838_, v___x_994_);
if (v___x_995_ == 0)
{
v___y_962_ = v___y_982_;
v___y_963_ = v___x_989_;
v___y_964_ = v___y_983_;
v___y_965_ = v_dec_984_;
v___y_966_ = v_decls_991_;
v___y_967_ = v___x_992_;
v___y_968_ = v_body_988_;
v___y_969_ = v___y_985_;
v___y_970_ = v___y_986_;
goto v___jp_961_;
}
else
{
lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_996_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__15));
v___x_997_ = l_Lean_Macro_throwErrorAt___redArg(v_val_993_, v___x_996_, v___y_985_, v___y_986_);
if (lean_ptr_tag(v___x_997_) == 0)
{
lean_object* v_a_998_; 
v_a_998_ = lean_ctor_get(v___x_997_, 1);
lean_inc(v_a_998_);
lean_dec_ref_known(v___x_997_, 2);
v___y_962_ = v___y_982_;
v___y_963_ = v___x_989_;
v___y_964_ = v___y_983_;
v___y_965_ = v_dec_984_;
v___y_966_ = v_decls_991_;
v___y_967_ = v___x_992_;
v___y_968_ = v_body_988_;
v___y_969_ = v___y_985_;
v___y_970_ = v_a_998_;
goto v___jp_961_;
}
else
{
lean_object* v_a_999_; lean_object* v_a_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1007_; 
lean_dec_ref_known(v___y_983_, 1);
lean_dec_ref(v_decls_991_);
lean_dec(v_body_988_);
lean_dec(v_dec_984_);
lean_dec(v_tk_837_);
v_a_999_ = lean_ctor_get(v___x_997_, 0);
v_a_1000_ = lean_ctor_get(v___x_997_, 1);
v_isSharedCheck_1007_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_1002_ = v___x_997_;
v_isShared_1003_ = v_isSharedCheck_1007_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_a_1000_);
lean_inc(v_a_999_);
lean_dec(v___x_997_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1007_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1005_; 
if (v_isShared_1003_ == 0)
{
v___x_1005_ = v___x_1002_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_a_999_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_a_1000_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
return v___x_1005_;
}
}
}
}
}
else
{
v___y_962_ = v___y_982_;
v___y_963_ = v___x_989_;
v___y_964_ = v___y_983_;
v___y_965_ = v_dec_984_;
v___y_966_ = v_decls_991_;
v___y_967_ = v___x_992_;
v___y_968_ = v_body_988_;
v___y_969_ = v___y_985_;
v___y_970_ = v___y_986_;
goto v___jp_961_;
}
}
v___jp_1008_:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
v___x_1012_ = lean_unsigned_to_nat(3u);
v___x_1013_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1012_);
v___x_1014_ = l_Lean_Syntax_isNone(v___x_1013_);
if (v___x_1014_ == 0)
{
uint8_t v___x_1015_; 
lean_inc(v___x_1013_);
v___x_1015_ = l_Lean_Syntax_matchesNull(v___x_1013_, v___x_838_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; 
lean_dec(v___x_1013_);
lean_dec(v_inv_1009_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1016_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1011_);
return v___x_1016_;
}
else
{
lean_object* v_dec_1017_; lean_object* v___x_1018_; uint8_t v___x_1019_; 
v_dec_1017_ = l_Lean_Syntax_getArg(v___x_1013_, v___x_744_);
lean_dec(v___x_1013_);
v___x_1018_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__17));
lean_inc(v_dec_1017_);
v___x_1019_ = l_Lean_Syntax_isOfKind(v_dec_1017_, v___x_1018_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; 
lean_dec(v_dec_1017_);
lean_dec(v_inv_1009_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1020_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1011_);
return v___x_1020_;
}
else
{
lean_object* v___x_1021_; 
v___x_1021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1021_, 0, v_dec_1017_);
v___y_982_ = v___x_1012_;
v___y_983_ = v_inv_1009_;
v_dec_984_ = v___x_1021_;
v___y_985_ = v___y_1010_;
v___y_986_ = v___y_1011_;
goto v___jp_981_;
}
}
}
else
{
lean_object* v___x_1022_; 
lean_dec(v___x_1013_);
v___x_1022_ = lean_box(0);
v___y_982_ = v___x_1012_;
v___y_983_ = v_inv_1009_;
v_dec_984_ = v___x_1022_;
v___y_985_ = v___y_1010_;
v___y_986_ = v___y_1011_;
goto v___jp_981_;
}
}
}
else
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v___y_1039_; lean_object* v___y_1040_; lean_object* v___y_1041_; lean_object* v___y_1042_; lean_object* v___y_1043_; lean_object* v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v___y_1085_; uint8_t v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v_x_1089_; lean_object* v_body_1090_; lean_object* v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v___y_1133_; uint8_t v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1136_; lean_object* v_h_x3f_1137_; lean_object* v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1201_; lean_object* v___y_1202_; lean_object* v___y_1203_; lean_object* v___y_1204_; uint8_t v___y_1205_; lean_object* v___y_1206_; lean_object* v___y_1207_; lean_object* v___y_1208_; lean_object* v___y_1209_; lean_object* v___y_1210_; uint8_t v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v_dec_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1250_; uint8_t v___y_1251_; lean_object* v___y_1252_; lean_object* v_inv_1253_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1290_; lean_object* v___y_1291_; lean_object* v___y_1292_; lean_object* v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___y_1298_; uint8_t v___x_1308_; lean_object* v___y_1310_; lean_object* v___y_1311_; lean_object* v___y_1312_; lean_object* v___y_1313_; lean_object* v___y_1314_; lean_object* v___y_1315_; lean_object* v_x_1316_; lean_object* v_body_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1357_; lean_object* v___y_1358_; lean_object* v___y_1359_; lean_object* v___y_1360_; lean_object* v___y_1361_; lean_object* v___y_1362_; lean_object* v_h_x3f_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; 
v___x_1033_ = l_Lean_Syntax_getArg(v___x_839_, v___x_744_);
v___x_1034_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4));
lean_inc(v___x_1033_);
v___x_1308_ = l_Lean_Syntax_isOfKind(v___x_1033_, v___x_1034_);
if (v___x_1308_ == 0)
{
lean_object* v___x_1426_; lean_object* v___y_1428_; lean_object* v___y_1429_; lean_object* v___y_1430_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; lean_object* v___y_1434_; lean_object* v___y_1435_; lean_object* v___y_1447_; lean_object* v___y_1448_; lean_object* v_dec_1449_; lean_object* v___y_1450_; lean_object* v___y_1451_; lean_object* v_inv_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___x_1487_; uint8_t v___x_1488_; 
lean_dec(v___x_1033_);
v___x_1426_ = lean_unsigned_to_nat(2u);
v___x_1487_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1426_);
v___x_1488_ = l_Lean_Syntax_isNone(v___x_1487_);
if (v___x_1488_ == 0)
{
uint8_t v___x_1489_; 
lean_inc(v___x_1487_);
v___x_1489_ = l_Lean_Syntax_matchesNull(v___x_1487_, v___x_838_);
if (v___x_1489_ == 0)
{
lean_object* v___x_1490_; 
lean_dec(v___x_1487_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1490_ = l_Lean_Macro_throwUnsupported___redArg(v_a_632_);
return v___x_1490_;
}
else
{
lean_object* v_inv_1491_; lean_object* v___x_1492_; uint8_t v___x_1493_; 
v_inv_1491_ = l_Lean_Syntax_getArg(v___x_1487_, v___x_744_);
lean_dec(v___x_1487_);
v___x_1492_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__19));
lean_inc(v_inv_1491_);
v___x_1493_ = l_Lean_Syntax_isOfKind(v_inv_1491_, v___x_1492_);
if (v___x_1493_ == 0)
{
lean_object* v___x_1494_; 
lean_dec(v_inv_1491_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1494_ = l_Lean_Macro_throwUnsupported___redArg(v_a_632_);
return v___x_1494_;
}
else
{
lean_object* v___x_1495_; 
v___x_1495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1495_, 0, v_inv_1491_);
v_inv_1473_ = v___x_1495_;
v___y_1474_ = v_a_631_;
v___y_1475_ = v_a_632_;
goto v___jp_1472_;
}
}
}
else
{
lean_object* v___x_1496_; 
lean_dec(v___x_1487_);
v___x_1496_ = lean_box(0);
v_inv_1473_ = v___x_1496_;
v___y_1474_ = v_a_631_;
v___y_1475_ = v_a_632_;
goto v___jp_1472_;
}
v___jp_1427_:
{
lean_object* v___x_1436_; uint8_t v___x_1437_; 
v___x_1436_ = lean_array_get(v___y_1429_, v___y_1430_, v___x_744_);
lean_inc(v___x_1436_);
v___x_1437_ = l_Lean_Syntax_isOfKind(v___x_1436_, v___x_1034_);
if (v___x_1437_ == 0)
{
lean_object* v___x_1438_; 
lean_dec(v___x_1436_);
lean_dec(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1428_);
lean_dec(v_tk_837_);
v___x_1438_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1435_);
return v___x_1438_;
}
else
{
lean_object* v___x_1439_; uint8_t v___x_1440_; 
v___x_1439_ = l_Lean_Syntax_getArg(v___x_1436_, v___x_744_);
v___x_1440_ = l_Lean_Syntax_isNone(v___x_1439_);
if (v___x_1440_ == 0)
{
uint8_t v___x_1441_; 
lean_inc(v___x_1439_);
v___x_1441_ = l_Lean_Syntax_matchesNull(v___x_1439_, v___x_1426_);
if (v___x_1441_ == 0)
{
lean_object* v___x_1442_; 
lean_dec(v___x_1439_);
lean_dec(v___x_1436_);
lean_dec(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v___y_1428_);
lean_dec(v_tk_837_);
v___x_1442_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1435_);
return v___x_1442_;
}
else
{
lean_object* v_h_x3f_1443_; lean_object* v___x_1444_; 
v_h_x3f_1443_ = l_Lean_Syntax_getArg(v___x_1439_, v___x_744_);
lean_dec(v___x_1439_);
v___x_1444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1444_, 0, v_h_x3f_1443_);
v___y_1357_ = v___y_1428_;
v___y_1358_ = v___x_1436_;
v___y_1359_ = v___y_1430_;
v___y_1360_ = v___y_1431_;
v___y_1361_ = v___y_1432_;
v___y_1362_ = v___y_1433_;
v_h_x3f_1363_ = v___x_1444_;
v___y_1364_ = v___y_1434_;
v___y_1365_ = v___y_1435_;
goto v___jp_1356_;
}
}
else
{
lean_object* v___x_1445_; 
lean_dec(v___x_1439_);
v___x_1445_ = lean_box(0);
v___y_1357_ = v___y_1428_;
v___y_1358_ = v___x_1436_;
v___y_1359_ = v___y_1430_;
v___y_1360_ = v___y_1431_;
v___y_1361_ = v___y_1432_;
v___y_1362_ = v___y_1433_;
v_h_x3f_1363_ = v___x_1445_;
v___y_1364_ = v___y_1434_;
v___y_1365_ = v___y_1435_;
goto v___jp_1356_;
}
}
}
v___jp_1446_:
{
lean_object* v___x_1452_; lean_object* v_body_1453_; lean_object* v_decls_1454_; lean_object* v_decls_1455_; lean_object* v___x_1456_; 
v___x_1452_ = lean_unsigned_to_nat(5u);
v_body_1453_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1452_);
lean_dec(v_stx_630_);
v_decls_1454_ = l_Lean_Syntax_getArgs(v___x_839_);
lean_dec(v___x_839_);
v_decls_1455_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_decls_1454_);
lean_dec_ref(v_decls_1454_);
v___x_1456_ = lean_box(0);
if (lean_obj_tag(v___y_1447_) == 1)
{
lean_object* v_val_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; 
v_val_1457_ = lean_ctor_get(v___y_1447_, 0);
v___x_1458_ = lean_array_get_size(v_decls_1455_);
v___x_1459_ = lean_nat_dec_lt(v___x_838_, v___x_1458_);
if (v___x_1459_ == 0)
{
v___y_1428_ = v_body_1453_;
v___y_1429_ = v___x_1456_;
v___y_1430_ = v_decls_1455_;
v___y_1431_ = v_dec_1449_;
v___y_1432_ = v___y_1447_;
v___y_1433_ = v___y_1448_;
v___y_1434_ = v___y_1450_;
v___y_1435_ = v___y_1451_;
goto v___jp_1427_;
}
else
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__15));
v___x_1461_ = l_Lean_Macro_throwErrorAt___redArg(v_val_1457_, v___x_1460_, v___y_1450_, v___y_1451_);
if (lean_ptr_tag(v___x_1461_) == 0)
{
lean_object* v_a_1462_; 
v_a_1462_ = lean_ctor_get(v___x_1461_, 1);
lean_inc(v_a_1462_);
lean_dec_ref_known(v___x_1461_, 2);
v___y_1428_ = v_body_1453_;
v___y_1429_ = v___x_1456_;
v___y_1430_ = v_decls_1455_;
v___y_1431_ = v_dec_1449_;
v___y_1432_ = v___y_1447_;
v___y_1433_ = v___y_1448_;
v___y_1434_ = v___y_1450_;
v___y_1435_ = v_a_1462_;
goto v___jp_1427_;
}
else
{
lean_object* v_a_1463_; lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1471_; 
lean_dec_ref_known(v___y_1447_, 1);
lean_dec_ref(v_decls_1455_);
lean_dec(v_body_1453_);
lean_dec(v_dec_1449_);
lean_dec(v_tk_837_);
v_a_1463_ = lean_ctor_get(v___x_1461_, 0);
v_a_1464_ = lean_ctor_get(v___x_1461_, 1);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1461_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1466_ = v___x_1461_;
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_inc(v_a_1463_);
lean_dec(v___x_1461_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1469_; 
if (v_isShared_1467_ == 0)
{
v___x_1469_ = v___x_1466_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v_a_1463_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_a_1464_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
}
}
else
{
v___y_1428_ = v_body_1453_;
v___y_1429_ = v___x_1456_;
v___y_1430_ = v_decls_1455_;
v___y_1431_ = v_dec_1449_;
v___y_1432_ = v___y_1447_;
v___y_1433_ = v___y_1448_;
v___y_1434_ = v___y_1450_;
v___y_1435_ = v___y_1451_;
goto v___jp_1427_;
}
}
v___jp_1472_:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; uint8_t v___x_1478_; 
v___x_1476_ = lean_unsigned_to_nat(3u);
v___x_1477_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1476_);
v___x_1478_ = l_Lean_Syntax_isNone(v___x_1477_);
if (v___x_1478_ == 0)
{
uint8_t v___x_1479_; 
lean_inc(v___x_1477_);
v___x_1479_ = l_Lean_Syntax_matchesNull(v___x_1477_, v___x_838_);
if (v___x_1479_ == 0)
{
lean_object* v___x_1480_; 
lean_dec(v___x_1477_);
lean_dec(v_inv_1473_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1480_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1475_);
return v___x_1480_;
}
else
{
lean_object* v_dec_1481_; lean_object* v___x_1482_; uint8_t v___x_1483_; 
v_dec_1481_ = l_Lean_Syntax_getArg(v___x_1477_, v___x_744_);
lean_dec(v___x_1477_);
v___x_1482_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__17));
lean_inc(v_dec_1481_);
v___x_1483_ = l_Lean_Syntax_isOfKind(v_dec_1481_, v___x_1482_);
if (v___x_1483_ == 0)
{
lean_object* v___x_1484_; 
lean_dec(v_dec_1481_);
lean_dec(v_inv_1473_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1484_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1475_);
return v___x_1484_;
}
else
{
lean_object* v___x_1485_; 
v___x_1485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1485_, 0, v_dec_1481_);
v___y_1447_ = v_inv_1473_;
v___y_1448_ = v___x_1476_;
v_dec_1449_ = v___x_1485_;
v___y_1450_ = v___y_1474_;
v___y_1451_ = v___y_1475_;
goto v___jp_1446_;
}
}
}
else
{
lean_object* v___x_1486_; 
lean_dec(v___x_1477_);
v___x_1486_ = lean_box(0);
v___y_1447_ = v_inv_1473_;
v___y_1448_ = v___x_1476_;
v_dec_1449_ = v___x_1486_;
v___y_1450_ = v___y_1474_;
v___y_1451_ = v___y_1475_;
goto v___jp_1446_;
}
}
}
else
{
lean_object* v___x_1497_; uint8_t v___x_1498_; 
v___x_1497_ = l_Lean_Syntax_getArg(v___x_1033_, v___x_744_);
v___x_1498_ = l_Lean_Syntax_isNone(v___x_1497_);
if (v___x_1498_ == 0)
{
lean_object* v___x_1499_; uint8_t v___x_1500_; lean_object* v___y_1502_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v_x_1508_; lean_object* v_body_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; 
v___x_1499_ = lean_unsigned_to_nat(2u);
v___x_1500_ = l_Lean_Syntax_matchesNull(v___x_1497_, v___x_1499_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1548_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v_h_x3f_1555_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1623_; lean_object* v___y_1624_; lean_object* v___y_1625_; lean_object* v___y_1637_; lean_object* v_dec_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v_inv_1662_; lean_object* v___y_1663_; lean_object* v___y_1664_; lean_object* v___x_1675_; uint8_t v___x_1676_; 
lean_dec(v___x_1033_);
v___x_1548_ = lean_unsigned_to_nat(3u);
v___x_1675_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1499_);
v___x_1676_ = l_Lean_Syntax_isNone(v___x_1675_);
if (v___x_1676_ == 0)
{
uint8_t v___x_1677_; 
lean_inc(v___x_1675_);
v___x_1677_ = l_Lean_Syntax_matchesNull(v___x_1675_, v___x_838_);
if (v___x_1677_ == 0)
{
lean_object* v___x_1678_; 
lean_dec(v___x_1675_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1678_ = l_Lean_Macro_throwUnsupported___redArg(v_a_632_);
return v___x_1678_;
}
else
{
lean_object* v_inv_1679_; lean_object* v___x_1680_; uint8_t v___x_1681_; 
v_inv_1679_ = l_Lean_Syntax_getArg(v___x_1675_, v___x_744_);
lean_dec(v___x_1675_);
v___x_1680_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__19));
lean_inc(v_inv_1679_);
v___x_1681_ = l_Lean_Syntax_isOfKind(v_inv_1679_, v___x_1680_);
if (v___x_1681_ == 0)
{
lean_object* v___x_1682_; 
lean_dec(v_inv_1679_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1682_ = l_Lean_Macro_throwUnsupported___redArg(v_a_632_);
return v___x_1682_;
}
else
{
lean_object* v___x_1683_; 
v___x_1683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1683_, 0, v_inv_1679_);
v_inv_1662_ = v___x_1683_;
v___y_1663_ = v_a_631_;
v___y_1664_ = v_a_632_;
goto v___jp_1661_;
}
}
}
else
{
lean_object* v___x_1684_; 
lean_dec(v___x_1675_);
v___x_1684_ = lean_box(0);
v_inv_1662_ = v___x_1684_;
v___y_1663_ = v_a_631_;
v___y_1664_ = v_a_632_;
goto v___jp_1661_;
}
v___jp_1549_:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v_doElems_1560_; uint8_t v___x_1561_; 
v___x_1558_ = l_Lean_Syntax_getArg(v___y_1554_, v___x_838_);
v___x_1559_ = l_Lean_Syntax_getArg(v___y_1554_, v___x_1548_);
lean_dec(v___y_1554_);
v_doElems_1560_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
v___x_1561_ = l_Lean_Syntax_isIdent(v___x_1558_);
if (v___x_1561_ == 0)
{
lean_object* v___x_1562_; uint8_t v___x_1563_; 
v___x_1562_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__10));
lean_inc(v___x_1558_);
v___x_1563_ = l_Lean_Syntax_isOfKind(v___x_1558_, v___x_1562_);
if (v___x_1563_ == 0)
{
lean_object* v___x_1564_; 
v___x_1564_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v___x_1558_, v___x_1563_, v___y_1556_, v___y_1557_);
if (lean_ptr_tag(v___x_1564_) == 0)
{
lean_object* v_a_1565_; lean_object* v_a_1566_; lean_object* v_ref_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
v_a_1565_ = lean_ctor_get(v___x_1564_, 0);
lean_inc_n(v_a_1565_, 2);
v_a_1566_ = lean_ctor_get(v___x_1564_, 1);
lean_inc(v_a_1566_);
lean_dec_ref_known(v___x_1564_, 2);
v_ref_1567_ = lean_ctor_get(v___y_1556_, 5);
v___x_1568_ = l_Lean_SourceInfo_fromRef(v_ref_1567_, v___x_1563_);
v___x_1569_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__3));
v___x_1570_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_1571_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__6));
v___x_1572_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__11));
v___x_1573_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30));
lean_inc_n(v___x_1568_, 15);
v___x_1574_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1568_);
lean_ctor_set(v___x_1574_, 1, v___x_1573_);
v___x_1575_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_1576_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1568_);
lean_ctor_set(v___x_1576_, 1, v___x_1570_);
lean_ctor_set(v___x_1576_, 2, v___x_1575_);
v___x_1577_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__12));
lean_inc_ref_n(v___x_1576_, 4);
v___x_1578_ = l_Lean_Syntax_node2(v___x_1568_, v___x_1577_, v___x_1576_, v_a_1565_);
v___x_1579_ = l_Lean_Syntax_node1(v___x_1568_, v___x_1570_, v___x_1578_);
v___x_1580_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39));
v___x_1581_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1568_);
lean_ctor_set(v___x_1581_, 1, v___x_1580_);
v___x_1582_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__13));
v___x_1583_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__14));
v___x_1584_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42));
v___x_1585_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1568_);
lean_ctor_set(v___x_1585_, 1, v___x_1584_);
v___x_1586_ = l_Lean_Syntax_node1(v___x_1568_, v___x_1570_, v___x_1558_);
v___x_1587_ = l_Lean_Syntax_node1(v___x_1568_, v___x_1570_, v___x_1586_);
v___x_1588_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_1589_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1568_);
lean_ctor_set(v___x_1589_, 1, v___x_1588_);
v___x_1590_ = l_Lean_Syntax_node4(v___x_1568_, v___x_1583_, v___x_1585_, v___x_1587_, v___x_1589_, v___y_1552_);
v___x_1591_ = l_Lean_Syntax_node1(v___x_1568_, v___x_1570_, v___x_1590_);
v___x_1592_ = l_Lean_Syntax_node1(v___x_1568_, v___x_1582_, v___x_1591_);
v___x_1593_ = l_Lean_Syntax_node7(v___x_1568_, v___x_1572_, v___x_1574_, v___x_1576_, v___x_1576_, v___x_1576_, v___x_1579_, v___x_1581_, v___x_1592_);
v___x_1594_ = l_Lean_Syntax_node2(v___x_1568_, v___x_1571_, v___x_1593_, v___x_1576_);
v___x_1595_ = l_Lean_Syntax_node1(v___x_1568_, v___x_1570_, v___x_1594_);
v___x_1596_ = l_Lean_Syntax_node1(v___x_1568_, v___x_1569_, v___x_1595_);
v___y_1502_ = v___y_1550_;
v___y_1503_ = v_doElems_1560_;
v___y_1504_ = v___y_1551_;
v___y_1505_ = v_h_x3f_1555_;
v___y_1506_ = v___y_1553_;
v___y_1507_ = v___x_1559_;
v_x_1508_ = v_a_1565_;
v_body_1509_ = v___x_1596_;
v___y_1510_ = v___y_1556_;
v___y_1511_ = v_a_1566_;
goto v___jp_1501_;
}
else
{
lean_object* v_a_1597_; lean_object* v_a_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1605_; 
lean_dec(v___x_1559_);
lean_dec(v___x_1558_);
lean_dec(v_h_x3f_1555_);
lean_dec_ref(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec(v___y_1550_);
lean_dec(v_tk_837_);
v_a_1597_ = lean_ctor_get(v___x_1564_, 0);
v_a_1598_ = lean_ctor_get(v___x_1564_, 1);
v_isSharedCheck_1605_ = !lean_is_exclusive(v___x_1564_);
if (v_isSharedCheck_1605_ == 0)
{
v___x_1600_ = v___x_1564_;
v_isShared_1601_ = v_isSharedCheck_1605_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_a_1598_);
lean_inc(v_a_1597_);
lean_dec(v___x_1564_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1605_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v___x_1603_; 
if (v_isShared_1601_ == 0)
{
v___x_1603_ = v___x_1600_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v_a_1597_);
lean_ctor_set(v_reuseFailAlloc_1604_, 1, v_a_1598_);
v___x_1603_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
return v___x_1603_;
}
}
}
}
else
{
lean_object* v___x_1606_; 
v___x_1606_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v___x_1558_, v___x_1561_, v___y_1556_, v___y_1557_);
lean_dec(v___x_1558_);
if (lean_ptr_tag(v___x_1606_) == 0)
{
lean_object* v_a_1607_; lean_object* v_a_1608_; 
v_a_1607_ = lean_ctor_get(v___x_1606_, 0);
lean_inc(v_a_1607_);
v_a_1608_ = lean_ctor_get(v___x_1606_, 1);
lean_inc(v_a_1608_);
lean_dec_ref_known(v___x_1606_, 2);
v___y_1502_ = v___y_1550_;
v___y_1503_ = v_doElems_1560_;
v___y_1504_ = v___y_1551_;
v___y_1505_ = v_h_x3f_1555_;
v___y_1506_ = v___y_1553_;
v___y_1507_ = v___x_1559_;
v_x_1508_ = v_a_1607_;
v_body_1509_ = v___y_1552_;
v___y_1510_ = v___y_1556_;
v___y_1511_ = v_a_1608_;
goto v___jp_1501_;
}
else
{
lean_object* v_a_1609_; lean_object* v_a_1610_; lean_object* v___x_1612_; uint8_t v_isShared_1613_; uint8_t v_isSharedCheck_1617_; 
lean_dec(v___x_1559_);
lean_dec(v_h_x3f_1555_);
lean_dec_ref(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec(v___y_1550_);
lean_dec(v_tk_837_);
v_a_1609_ = lean_ctor_get(v___x_1606_, 0);
v_a_1610_ = lean_ctor_get(v___x_1606_, 1);
v_isSharedCheck_1617_ = !lean_is_exclusive(v___x_1606_);
if (v_isSharedCheck_1617_ == 0)
{
v___x_1612_ = v___x_1606_;
v_isShared_1613_ = v_isSharedCheck_1617_;
goto v_resetjp_1611_;
}
else
{
lean_inc(v_a_1610_);
lean_inc(v_a_1609_);
lean_dec(v___x_1606_);
v___x_1612_ = lean_box(0);
v_isShared_1613_ = v_isSharedCheck_1617_;
goto v_resetjp_1611_;
}
v_resetjp_1611_:
{
lean_object* v___x_1615_; 
if (v_isShared_1613_ == 0)
{
v___x_1615_ = v___x_1612_;
goto v_reusejp_1614_;
}
else
{
lean_object* v_reuseFailAlloc_1616_; 
v_reuseFailAlloc_1616_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1616_, 0, v_a_1609_);
lean_ctor_set(v_reuseFailAlloc_1616_, 1, v_a_1610_);
v___x_1615_ = v_reuseFailAlloc_1616_;
goto v_reusejp_1614_;
}
v_reusejp_1614_:
{
return v___x_1615_;
}
}
}
}
}
else
{
v___y_1502_ = v___y_1550_;
v___y_1503_ = v_doElems_1560_;
v___y_1504_ = v___y_1551_;
v___y_1505_ = v_h_x3f_1555_;
v___y_1506_ = v___y_1553_;
v___y_1507_ = v___x_1559_;
v_x_1508_ = v___x_1558_;
v_body_1509_ = v___y_1552_;
v___y_1510_ = v___y_1556_;
v___y_1511_ = v___y_1557_;
goto v___jp_1501_;
}
}
v___jp_1618_:
{
lean_object* v___x_1626_; uint8_t v___x_1627_; 
v___x_1626_ = lean_array_get(v___y_1623_, v___y_1622_, v___x_744_);
lean_inc(v___x_1626_);
v___x_1627_ = l_Lean_Syntax_isOfKind(v___x_1626_, v___x_1034_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1628_; 
lean_dec(v___x_1626_);
lean_dec_ref(v___y_1622_);
lean_dec(v___y_1621_);
lean_dec(v___y_1620_);
lean_dec(v___y_1619_);
lean_dec(v_tk_837_);
v___x_1628_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1625_);
return v___x_1628_;
}
else
{
lean_object* v___x_1629_; uint8_t v___x_1630_; 
v___x_1629_ = l_Lean_Syntax_getArg(v___x_1626_, v___x_744_);
v___x_1630_ = l_Lean_Syntax_isNone(v___x_1629_);
if (v___x_1630_ == 0)
{
uint8_t v___x_1631_; 
lean_inc(v___x_1629_);
v___x_1631_ = l_Lean_Syntax_matchesNull(v___x_1629_, v___x_1499_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; 
lean_dec(v___x_1629_);
lean_dec(v___x_1626_);
lean_dec_ref(v___y_1622_);
lean_dec(v___y_1621_);
lean_dec(v___y_1620_);
lean_dec(v___y_1619_);
lean_dec(v_tk_837_);
v___x_1632_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1625_);
return v___x_1632_;
}
else
{
lean_object* v_h_x3f_1633_; lean_object* v___x_1634_; 
v_h_x3f_1633_ = l_Lean_Syntax_getArg(v___x_1629_, v___x_744_);
lean_dec(v___x_1629_);
v___x_1634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1634_, 0, v_h_x3f_1633_);
v___y_1550_ = v___y_1619_;
v___y_1551_ = v___y_1620_;
v___y_1552_ = v___y_1621_;
v___y_1553_ = v___y_1622_;
v___y_1554_ = v___x_1626_;
v_h_x3f_1555_ = v___x_1634_;
v___y_1556_ = v___y_1624_;
v___y_1557_ = v___y_1625_;
goto v___jp_1549_;
}
}
else
{
lean_object* v___x_1635_; 
lean_dec(v___x_1629_);
v___x_1635_ = lean_box(0);
v___y_1550_ = v___y_1619_;
v___y_1551_ = v___y_1620_;
v___y_1552_ = v___y_1621_;
v___y_1553_ = v___y_1622_;
v___y_1554_ = v___x_1626_;
v_h_x3f_1555_ = v___x_1635_;
v___y_1556_ = v___y_1624_;
v___y_1557_ = v___y_1625_;
goto v___jp_1549_;
}
}
}
v___jp_1636_:
{
lean_object* v___x_1641_; lean_object* v_body_1642_; lean_object* v_decls_1643_; lean_object* v_decls_1644_; lean_object* v___x_1645_; 
v___x_1641_ = lean_unsigned_to_nat(5u);
v_body_1642_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1641_);
lean_dec(v_stx_630_);
v_decls_1643_ = l_Lean_Syntax_getArgs(v___x_839_);
lean_dec(v___x_839_);
v_decls_1644_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_decls_1643_);
lean_dec_ref(v_decls_1643_);
v___x_1645_ = lean_box(0);
if (lean_obj_tag(v___y_1637_) == 1)
{
lean_object* v_val_1646_; lean_object* v___x_1647_; uint8_t v___x_1648_; 
v_val_1646_ = lean_ctor_get(v___y_1637_, 0);
v___x_1647_ = lean_array_get_size(v_decls_1644_);
v___x_1648_ = lean_nat_dec_lt(v___x_838_, v___x_1647_);
if (v___x_1648_ == 0)
{
v___y_1619_ = v_dec_1638_;
v___y_1620_ = v___y_1637_;
v___y_1621_ = v_body_1642_;
v___y_1622_ = v_decls_1644_;
v___y_1623_ = v___x_1645_;
v___y_1624_ = v___y_1639_;
v___y_1625_ = v___y_1640_;
goto v___jp_1618_;
}
else
{
lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1649_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__15));
v___x_1650_ = l_Lean_Macro_throwErrorAt___redArg(v_val_1646_, v___x_1649_, v___y_1639_, v___y_1640_);
if (lean_ptr_tag(v___x_1650_) == 0)
{
lean_object* v_a_1651_; 
v_a_1651_ = lean_ctor_get(v___x_1650_, 1);
lean_inc(v_a_1651_);
lean_dec_ref_known(v___x_1650_, 2);
v___y_1619_ = v_dec_1638_;
v___y_1620_ = v___y_1637_;
v___y_1621_ = v_body_1642_;
v___y_1622_ = v_decls_1644_;
v___y_1623_ = v___x_1645_;
v___y_1624_ = v___y_1639_;
v___y_1625_ = v_a_1651_;
goto v___jp_1618_;
}
else
{
lean_object* v_a_1652_; lean_object* v_a_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1660_; 
lean_dec_ref_known(v___y_1637_, 1);
lean_dec_ref(v_decls_1644_);
lean_dec(v_body_1642_);
lean_dec(v_dec_1638_);
lean_dec(v_tk_837_);
v_a_1652_ = lean_ctor_get(v___x_1650_, 0);
v_a_1653_ = lean_ctor_get(v___x_1650_, 1);
v_isSharedCheck_1660_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1660_ == 0)
{
v___x_1655_ = v___x_1650_;
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_a_1653_);
lean_inc(v_a_1652_);
lean_dec(v___x_1650_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1660_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1658_; 
if (v_isShared_1656_ == 0)
{
v___x_1658_ = v___x_1655_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_a_1652_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v_a_1653_);
v___x_1658_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
return v___x_1658_;
}
}
}
}
}
else
{
v___y_1619_ = v_dec_1638_;
v___y_1620_ = v___y_1637_;
v___y_1621_ = v_body_1642_;
v___y_1622_ = v_decls_1644_;
v___y_1623_ = v___x_1645_;
v___y_1624_ = v___y_1639_;
v___y_1625_ = v___y_1640_;
goto v___jp_1618_;
}
}
v___jp_1661_:
{
lean_object* v___x_1665_; uint8_t v___x_1666_; 
v___x_1665_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1548_);
v___x_1666_ = l_Lean_Syntax_isNone(v___x_1665_);
if (v___x_1666_ == 0)
{
uint8_t v___x_1667_; 
lean_inc(v___x_1665_);
v___x_1667_ = l_Lean_Syntax_matchesNull(v___x_1665_, v___x_838_);
if (v___x_1667_ == 0)
{
lean_object* v___x_1668_; 
lean_dec(v___x_1665_);
lean_dec(v_inv_1662_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1668_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1664_);
return v___x_1668_;
}
else
{
lean_object* v_dec_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; 
v_dec_1669_ = l_Lean_Syntax_getArg(v___x_1665_, v___x_744_);
lean_dec(v___x_1665_);
v___x_1670_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__17));
lean_inc(v_dec_1669_);
v___x_1671_ = l_Lean_Syntax_isOfKind(v_dec_1669_, v___x_1670_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; 
lean_dec(v_dec_1669_);
lean_dec(v_inv_1662_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1672_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1664_);
return v___x_1672_;
}
else
{
lean_object* v___x_1673_; 
v___x_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1673_, 0, v_dec_1669_);
v___y_1637_ = v_inv_1662_;
v_dec_1638_ = v___x_1673_;
v___y_1639_ = v___y_1663_;
v___y_1640_ = v___y_1664_;
goto v___jp_1636_;
}
}
}
else
{
lean_object* v___x_1674_; 
lean_dec(v___x_1665_);
v___x_1674_ = lean_box(0);
v___y_1637_ = v_inv_1662_;
v_dec_1638_ = v___x_1674_;
v___y_1639_ = v___y_1663_;
v___y_1640_ = v___y_1664_;
goto v___jp_1636_;
}
}
}
else
{
v___y_1267_ = v_a_631_;
v___y_1268_ = v_a_632_;
goto v___jp_1266_;
}
v___jp_1501_:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1512_ = lean_array_get_size(v___y_1506_);
v___x_1513_ = l_Array_toSubarray___redArg(v___y_1506_, v___x_838_, v___x_1512_);
lean_inc_ref(v___y_1503_);
v___x_1514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___y_1503_);
lean_ctor_set(v___x_1514_, 1, v_body_1509_);
v___x_1515_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg(v___x_1500_, v___x_1513_, v___x_1514_, v___y_1510_, v___y_1511_);
if (lean_ptr_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; lean_object* v_a_1517_; lean_object* v_fst_1518_; lean_object* v_snd_1519_; lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1538_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc(v_a_1516_);
v_a_1517_ = lean_ctor_get(v___x_1515_, 1);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1515_, 2);
v_fst_1518_ = lean_ctor_get(v_a_1516_, 0);
v_snd_1519_ = lean_ctor_get(v_a_1516_, 1);
v_isSharedCheck_1538_ = !lean_is_exclusive(v_a_1516_);
if (v_isSharedCheck_1538_ == 0)
{
v___x_1521_ = v_a_1516_;
v_isShared_1522_ = v_isSharedCheck_1538_;
goto v_resetjp_1520_;
}
else
{
lean_inc(v_snd_1519_);
lean_inc(v_fst_1518_);
lean_dec(v_a_1516_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1538_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v_ref_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1529_; 
v_ref_1523_ = lean_ctor_get(v___y_1510_, 5);
v___x_1524_ = l_Lean_SourceInfo_fromRef(v_ref_1523_, v___x_1500_);
v___x_1525_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__6));
v___x_1526_ = l_Lean_SourceInfo_fromRef(v_tk_837_, v___x_742_);
lean_dec(v_tk_837_);
v___x_1527_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__7));
if (v_isShared_1522_ == 0)
{
lean_ctor_set_tag(v___x_1521_, 2);
lean_ctor_set(v___x_1521_, 1, v___x_1527_);
lean_ctor_set(v___x_1521_, 0, v___x_1526_);
v___x_1529_ = v___x_1521_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v___x_1526_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v___x_1527_);
v___x_1529_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1530_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_1531_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
if (lean_obj_tag(v___y_1505_) == 1)
{
lean_object* v_val_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; 
v_val_1532_ = lean_ctor_get(v___y_1505_, 0);
lean_inc(v_val_1532_);
lean_dec_ref_known(v___y_1505_, 1);
v___x_1533_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__8));
lean_inc(v___x_1524_);
v___x_1534_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1534_, 0, v___x_1524_);
lean_ctor_set(v___x_1534_, 1, v___x_1533_);
v___x_1535_ = l_Array_mkArray2___redArg(v_val_1532_, v___x_1534_);
v___y_1036_ = v___y_1502_;
v___y_1037_ = v___y_1504_;
v___y_1038_ = v___x_1531_;
v___y_1039_ = v_fst_1518_;
v___y_1040_ = v___x_1525_;
v___y_1041_ = v___x_1530_;
v___y_1042_ = v_snd_1519_;
v___y_1043_ = v_x_1508_;
v___y_1044_ = v_a_1517_;
v___y_1045_ = v___x_1529_;
v___y_1046_ = v___y_1507_;
v___y_1047_ = v___x_1524_;
v___y_1048_ = v___x_1535_;
goto v___jp_1035_;
}
else
{
lean_object* v___x_1536_; 
lean_dec(v___y_1505_);
v___x_1536_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_1036_ = v___y_1502_;
v___y_1037_ = v___y_1504_;
v___y_1038_ = v___x_1531_;
v___y_1039_ = v_fst_1518_;
v___y_1040_ = v___x_1525_;
v___y_1041_ = v___x_1530_;
v___y_1042_ = v_snd_1519_;
v___y_1043_ = v_x_1508_;
v___y_1044_ = v_a_1517_;
v___y_1045_ = v___x_1529_;
v___y_1046_ = v___y_1507_;
v___y_1047_ = v___x_1524_;
v___y_1048_ = v___x_1536_;
goto v___jp_1035_;
}
}
}
}
else
{
lean_object* v_a_1539_; lean_object* v_a_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1547_; 
lean_dec(v_x_1508_);
lean_dec(v___y_1507_);
lean_dec(v___y_1505_);
lean_dec(v___y_1504_);
lean_dec(v___y_1502_);
lean_dec(v_tk_837_);
v_a_1539_ = lean_ctor_get(v___x_1515_, 0);
v_a_1540_ = lean_ctor_get(v___x_1515_, 1);
v_isSharedCheck_1547_ = !lean_is_exclusive(v___x_1515_);
if (v_isSharedCheck_1547_ == 0)
{
v___x_1542_ = v___x_1515_;
v_isShared_1543_ = v_isSharedCheck_1547_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_a_1540_);
lean_inc(v_a_1539_);
lean_dec(v___x_1515_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1547_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1545_; 
if (v_isShared_1543_ == 0)
{
v___x_1545_ = v___x_1542_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v_a_1539_);
lean_ctor_set(v_reuseFailAlloc_1546_, 1, v_a_1540_);
v___x_1545_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
return v___x_1545_;
}
}
}
}
}
else
{
lean_dec(v___x_1497_);
v___y_1267_ = v_a_631_;
v___y_1268_ = v_a_632_;
goto v___jp_1266_;
}
}
v___jp_1035_:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
lean_inc_ref(v___y_1038_);
v___x_1049_ = l_Array_append___redArg(v___y_1038_, v___y_1048_);
lean_dec_ref(v___y_1048_);
lean_inc_n(v___y_1041_, 2);
lean_inc_n(v___y_1047_, 4);
v___x_1050_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1050_, 0, v___y_1047_);
lean_ctor_set(v___x_1050_, 1, v___y_1041_);
lean_ctor_set(v___x_1050_, 2, v___x_1049_);
v___x_1051_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__5));
v___x_1052_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___y_1047_);
lean_ctor_set(v___x_1052_, 1, v___x_1051_);
v___x_1053_ = l_Lean_Syntax_node4(v___y_1047_, v___x_1034_, v___x_1050_, v___y_1043_, v___x_1052_, v___y_1046_);
v___x_1054_ = l_Lean_Syntax_node1(v___y_1047_, v___y_1041_, v___x_1053_);
if (lean_obj_tag(v___y_1037_) == 1)
{
lean_object* v_val_1055_; lean_object* v___x_1056_; 
v_val_1055_ = lean_ctor_get(v___y_1037_, 0);
lean_inc(v_val_1055_);
lean_dec_ref_known(v___y_1037_, 1);
v___x_1056_ = l_Array_mkArray1___redArg(v_val_1055_);
v___y_746_ = v___y_1036_;
v___y_747_ = v___x_1054_;
v___y_748_ = v___y_1038_;
v___y_749_ = v___y_1040_;
v___y_750_ = v___y_1039_;
v___y_751_ = v___y_1041_;
v___y_752_ = v___y_1042_;
v___y_753_ = v___y_1045_;
v___y_754_ = v___y_1044_;
v___y_755_ = v___y_1047_;
v___y_756_ = v___x_1056_;
goto v___jp_745_;
}
else
{
lean_object* v___x_1057_; 
lean_dec(v___y_1037_);
v___x_1057_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_746_ = v___y_1036_;
v___y_747_ = v___x_1054_;
v___y_748_ = v___y_1038_;
v___y_749_ = v___y_1040_;
v___y_750_ = v___y_1039_;
v___y_751_ = v___y_1041_;
v___y_752_ = v___y_1042_;
v___y_753_ = v___y_1045_;
v___y_754_ = v___y_1044_;
v___y_755_ = v___y_1047_;
v___y_756_ = v___x_1057_;
goto v___jp_745_;
}
}
v___jp_1058_:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
lean_inc_ref(v___y_1070_);
v___x_1072_ = l_Array_append___redArg(v___y_1070_, v___y_1071_);
lean_dec_ref(v___y_1071_);
lean_inc_n(v___y_1060_, 2);
lean_inc_n(v___y_1062_, 4);
v___x_1073_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1073_, 0, v___y_1062_);
lean_ctor_set(v___x_1073_, 1, v___y_1060_);
lean_ctor_set(v___x_1073_, 2, v___x_1072_);
v___x_1074_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__5));
v___x_1075_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___y_1062_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
v___x_1076_ = l_Lean_Syntax_node4(v___y_1062_, v___x_1034_, v___x_1073_, v___y_1063_, v___x_1075_, v___y_1068_);
v___x_1077_ = l_Lean_Syntax_node1(v___y_1062_, v___y_1060_, v___x_1076_);
if (lean_obj_tag(v___y_1064_) == 1)
{
lean_object* v_val_1078_; lean_object* v___x_1079_; 
v_val_1078_ = lean_ctor_get(v___y_1064_, 0);
lean_inc(v_val_1078_);
lean_dec_ref_known(v___y_1064_, 1);
v___x_1079_ = l_Array_mkArray1___redArg(v_val_1078_);
v___y_763_ = v___y_1059_;
v___y_764_ = v___y_1060_;
v___y_765_ = v___y_1061_;
v___y_766_ = v___y_1062_;
v___y_767_ = v___y_1065_;
v___y_768_ = v___y_1066_;
v___y_769_ = v___x_1077_;
v___y_770_ = v___y_1067_;
v___y_771_ = v___y_1069_;
v___y_772_ = v___y_1070_;
v___y_773_ = v___x_1079_;
goto v___jp_762_;
}
else
{
lean_object* v___x_1080_; 
lean_dec(v___y_1064_);
v___x_1080_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_763_ = v___y_1059_;
v___y_764_ = v___y_1060_;
v___y_765_ = v___y_1061_;
v___y_766_ = v___y_1062_;
v___y_767_ = v___y_1065_;
v___y_768_ = v___y_1066_;
v___y_769_ = v___x_1077_;
v___y_770_ = v___y_1067_;
v___y_771_ = v___y_1069_;
v___y_772_ = v___y_1070_;
v___y_773_ = v___x_1080_;
goto v___jp_762_;
}
}
v___jp_1081_:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1093_ = lean_array_get_size(v___y_1084_);
v___x_1094_ = l_Array_toSubarray___redArg(v___y_1084_, v___x_838_, v___x_1093_);
lean_inc_ref(v___y_1083_);
v___x_1095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1095_, 0, v___y_1083_);
lean_ctor_set(v___x_1095_, 1, v_body_1090_);
v___x_1096_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg(v___y_1086_, v___x_1094_, v___x_1095_, v___y_1091_, v___y_1092_);
if (lean_ptr_tag(v___x_1096_) == 0)
{
lean_object* v_a_1097_; lean_object* v_a_1098_; lean_object* v_fst_1099_; lean_object* v_snd_1100_; lean_object* v___x_1102_; uint8_t v_isShared_1103_; uint8_t v_isSharedCheck_1119_; 
v_a_1097_ = lean_ctor_get(v___x_1096_, 0);
lean_inc(v_a_1097_);
v_a_1098_ = lean_ctor_get(v___x_1096_, 1);
lean_inc(v_a_1098_);
lean_dec_ref_known(v___x_1096_, 2);
v_fst_1099_ = lean_ctor_get(v_a_1097_, 0);
v_snd_1100_ = lean_ctor_get(v_a_1097_, 1);
v_isSharedCheck_1119_ = !lean_is_exclusive(v_a_1097_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1102_ = v_a_1097_;
v_isShared_1103_ = v_isSharedCheck_1119_;
goto v_resetjp_1101_;
}
else
{
lean_inc(v_snd_1100_);
lean_inc(v_fst_1099_);
lean_dec(v_a_1097_);
v___x_1102_ = lean_box(0);
v_isShared_1103_ = v_isSharedCheck_1119_;
goto v_resetjp_1101_;
}
v_resetjp_1101_:
{
lean_object* v_ref_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1110_; 
v_ref_1104_ = lean_ctor_get(v___y_1091_, 5);
v___x_1105_ = l_Lean_SourceInfo_fromRef(v_ref_1104_, v___y_1086_);
v___x_1106_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__6));
v___x_1107_ = l_Lean_SourceInfo_fromRef(v_tk_837_, v___x_742_);
lean_dec(v_tk_837_);
v___x_1108_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__7));
if (v_isShared_1103_ == 0)
{
lean_ctor_set_tag(v___x_1102_, 2);
lean_ctor_set(v___x_1102_, 1, v___x_1108_);
lean_ctor_set(v___x_1102_, 0, v___x_1107_);
v___x_1110_ = v___x_1102_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v___x_1107_);
lean_ctor_set(v_reuseFailAlloc_1118_, 1, v___x_1108_);
v___x_1110_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; 
v___x_1111_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_1112_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
if (lean_obj_tag(v___y_1082_) == 1)
{
lean_object* v_val_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v_val_1113_ = lean_ctor_get(v___y_1082_, 0);
lean_inc(v_val_1113_);
lean_dec_ref_known(v___y_1082_, 1);
v___x_1114_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__8));
lean_inc(v___x_1105_);
v___x_1115_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1105_);
lean_ctor_set(v___x_1115_, 1, v___x_1114_);
v___x_1116_ = l_Array_mkArray2___redArg(v_val_1113_, v___x_1115_);
v___y_1059_ = v_fst_1099_;
v___y_1060_ = v___x_1111_;
v___y_1061_ = v___y_1085_;
v___y_1062_ = v___x_1105_;
v___y_1063_ = v_x_1089_;
v___y_1064_ = v___y_1087_;
v___y_1065_ = v___x_1106_;
v___y_1066_ = v___x_1110_;
v___y_1067_ = v_snd_1100_;
v___y_1068_ = v___y_1088_;
v___y_1069_ = v_a_1098_;
v___y_1070_ = v___x_1112_;
v___y_1071_ = v___x_1116_;
goto v___jp_1058_;
}
else
{
lean_object* v___x_1117_; 
lean_dec(v___y_1082_);
v___x_1117_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_1059_ = v_fst_1099_;
v___y_1060_ = v___x_1111_;
v___y_1061_ = v___y_1085_;
v___y_1062_ = v___x_1105_;
v___y_1063_ = v_x_1089_;
v___y_1064_ = v___y_1087_;
v___y_1065_ = v___x_1106_;
v___y_1066_ = v___x_1110_;
v___y_1067_ = v_snd_1100_;
v___y_1068_ = v___y_1088_;
v___y_1069_ = v_a_1098_;
v___y_1070_ = v___x_1112_;
v___y_1071_ = v___x_1117_;
goto v___jp_1058_;
}
}
}
}
else
{
lean_object* v_a_1120_; lean_object* v_a_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1128_; 
lean_dec(v_x_1089_);
lean_dec(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec(v___y_1085_);
lean_dec(v___y_1082_);
lean_dec(v_tk_837_);
v_a_1120_ = lean_ctor_get(v___x_1096_, 0);
v_a_1121_ = lean_ctor_get(v___x_1096_, 1);
v_isSharedCheck_1128_ = !lean_is_exclusive(v___x_1096_);
if (v_isSharedCheck_1128_ == 0)
{
v___x_1123_ = v___x_1096_;
v_isShared_1124_ = v_isSharedCheck_1128_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_a_1121_);
lean_inc(v_a_1120_);
lean_dec(v___x_1096_);
v___x_1123_ = lean_box(0);
v_isShared_1124_ = v_isSharedCheck_1128_;
goto v_resetjp_1122_;
}
v_resetjp_1122_:
{
lean_object* v___x_1126_; 
if (v_isShared_1124_ == 0)
{
v___x_1126_ = v___x_1123_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_a_1120_);
lean_ctor_set(v_reuseFailAlloc_1127_, 1, v_a_1121_);
v___x_1126_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
return v___x_1126_;
}
}
}
}
v___jp_1129_:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v_doElems_1142_; uint8_t v___x_1143_; 
v___x_1140_ = l_Lean_Syntax_getArg(v___y_1133_, v___x_838_);
v___x_1141_ = l_Lean_Syntax_getArg(v___y_1133_, v___y_1136_);
lean_dec(v___y_1133_);
v_doElems_1142_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
v___x_1143_ = l_Lean_Syntax_isIdent(v___x_1140_);
if (v___x_1143_ == 0)
{
lean_object* v___x_1144_; uint8_t v___x_1145_; 
v___x_1144_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__10));
lean_inc(v___x_1140_);
v___x_1145_ = l_Lean_Syntax_isOfKind(v___x_1140_, v___x_1144_);
if (v___x_1145_ == 0)
{
lean_object* v___x_1146_; 
v___x_1146_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v___x_1140_, v___x_1145_, v___y_1138_, v___y_1139_);
if (lean_ptr_tag(v___x_1146_) == 0)
{
lean_object* v_a_1147_; lean_object* v_a_1148_; lean_object* v_ref_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v_a_1147_ = lean_ctor_get(v___x_1146_, 0);
lean_inc_n(v_a_1147_, 2);
v_a_1148_ = lean_ctor_get(v___x_1146_, 1);
lean_inc(v_a_1148_);
lean_dec_ref_known(v___x_1146_, 2);
v_ref_1149_ = lean_ctor_get(v___y_1138_, 5);
v___x_1150_ = l_Lean_SourceInfo_fromRef(v_ref_1149_, v___x_1145_);
v___x_1151_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__3));
v___x_1152_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_1153_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__6));
v___x_1154_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__11));
v___x_1155_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30));
lean_inc_n(v___x_1150_, 15);
v___x_1156_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1150_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
v___x_1157_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_1158_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1150_);
lean_ctor_set(v___x_1158_, 1, v___x_1152_);
lean_ctor_set(v___x_1158_, 2, v___x_1157_);
v___x_1159_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__12));
lean_inc_ref_n(v___x_1158_, 4);
v___x_1160_ = l_Lean_Syntax_node2(v___x_1150_, v___x_1159_, v___x_1158_, v_a_1147_);
v___x_1161_ = l_Lean_Syntax_node1(v___x_1150_, v___x_1152_, v___x_1160_);
v___x_1162_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39));
v___x_1163_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1163_, 0, v___x_1150_);
lean_ctor_set(v___x_1163_, 1, v___x_1162_);
v___x_1164_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__13));
v___x_1165_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__14));
v___x_1166_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42));
v___x_1167_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1167_, 0, v___x_1150_);
lean_ctor_set(v___x_1167_, 1, v___x_1166_);
v___x_1168_ = l_Lean_Syntax_node1(v___x_1150_, v___x_1152_, v___x_1140_);
v___x_1169_ = l_Lean_Syntax_node1(v___x_1150_, v___x_1152_, v___x_1168_);
v___x_1170_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_1171_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1150_);
lean_ctor_set(v___x_1171_, 1, v___x_1170_);
v___x_1172_ = l_Lean_Syntax_node4(v___x_1150_, v___x_1165_, v___x_1167_, v___x_1169_, v___x_1171_, v___y_1130_);
v___x_1173_ = l_Lean_Syntax_node1(v___x_1150_, v___x_1152_, v___x_1172_);
v___x_1174_ = l_Lean_Syntax_node1(v___x_1150_, v___x_1164_, v___x_1173_);
v___x_1175_ = l_Lean_Syntax_node7(v___x_1150_, v___x_1154_, v___x_1156_, v___x_1158_, v___x_1158_, v___x_1158_, v___x_1161_, v___x_1163_, v___x_1174_);
v___x_1176_ = l_Lean_Syntax_node2(v___x_1150_, v___x_1153_, v___x_1175_, v___x_1158_);
v___x_1177_ = l_Lean_Syntax_node1(v___x_1150_, v___x_1152_, v___x_1176_);
v___x_1178_ = l_Lean_Syntax_node1(v___x_1150_, v___x_1151_, v___x_1177_);
v___y_1082_ = v_h_x3f_1137_;
v___y_1083_ = v_doElems_1142_;
v___y_1084_ = v___y_1131_;
v___y_1085_ = v___y_1132_;
v___y_1086_ = v___y_1134_;
v___y_1087_ = v___y_1135_;
v___y_1088_ = v___x_1141_;
v_x_1089_ = v_a_1147_;
v_body_1090_ = v___x_1178_;
v___y_1091_ = v___y_1138_;
v___y_1092_ = v_a_1148_;
goto v___jp_1081_;
}
else
{
lean_object* v_a_1179_; lean_object* v_a_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1187_; 
lean_dec(v___x_1141_);
lean_dec(v___x_1140_);
lean_dec(v_h_x3f_1137_);
lean_dec(v___y_1135_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec(v_tk_837_);
v_a_1179_ = lean_ctor_get(v___x_1146_, 0);
v_a_1180_ = lean_ctor_get(v___x_1146_, 1);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1146_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1182_ = v___x_1146_;
v_isShared_1183_ = v_isSharedCheck_1187_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_a_1180_);
lean_inc(v_a_1179_);
lean_dec(v___x_1146_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1187_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v___x_1185_; 
if (v_isShared_1183_ == 0)
{
v___x_1185_ = v___x_1182_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v_a_1179_);
lean_ctor_set(v_reuseFailAlloc_1186_, 1, v_a_1180_);
v___x_1185_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
return v___x_1185_;
}
}
}
}
else
{
lean_object* v___x_1188_; 
v___x_1188_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v___x_1140_, v___x_1143_, v___y_1138_, v___y_1139_);
lean_dec(v___x_1140_);
if (lean_ptr_tag(v___x_1188_) == 0)
{
lean_object* v_a_1189_; lean_object* v_a_1190_; 
v_a_1189_ = lean_ctor_get(v___x_1188_, 0);
lean_inc(v_a_1189_);
v_a_1190_ = lean_ctor_get(v___x_1188_, 1);
lean_inc(v_a_1190_);
lean_dec_ref_known(v___x_1188_, 2);
v___y_1082_ = v_h_x3f_1137_;
v___y_1083_ = v_doElems_1142_;
v___y_1084_ = v___y_1131_;
v___y_1085_ = v___y_1132_;
v___y_1086_ = v___y_1134_;
v___y_1087_ = v___y_1135_;
v___y_1088_ = v___x_1141_;
v_x_1089_ = v_a_1189_;
v_body_1090_ = v___y_1130_;
v___y_1091_ = v___y_1138_;
v___y_1092_ = v_a_1190_;
goto v___jp_1081_;
}
else
{
lean_object* v_a_1191_; lean_object* v_a_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1199_; 
lean_dec(v___x_1141_);
lean_dec(v_h_x3f_1137_);
lean_dec(v___y_1135_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec(v_tk_837_);
v_a_1191_ = lean_ctor_get(v___x_1188_, 0);
v_a_1192_ = lean_ctor_get(v___x_1188_, 1);
v_isSharedCheck_1199_ = !lean_is_exclusive(v___x_1188_);
if (v_isSharedCheck_1199_ == 0)
{
v___x_1194_ = v___x_1188_;
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_a_1192_);
lean_inc(v_a_1191_);
lean_dec(v___x_1188_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1199_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1197_; 
if (v_isShared_1195_ == 0)
{
v___x_1197_ = v___x_1194_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1198_; 
v_reuseFailAlloc_1198_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1198_, 0, v_a_1191_);
lean_ctor_set(v_reuseFailAlloc_1198_, 1, v_a_1192_);
v___x_1197_ = v_reuseFailAlloc_1198_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
return v___x_1197_;
}
}
}
}
}
else
{
v___y_1082_ = v_h_x3f_1137_;
v___y_1083_ = v_doElems_1142_;
v___y_1084_ = v___y_1131_;
v___y_1085_ = v___y_1132_;
v___y_1086_ = v___y_1134_;
v___y_1087_ = v___y_1135_;
v___y_1088_ = v___x_1141_;
v_x_1089_ = v___x_1140_;
v_body_1090_ = v___y_1130_;
v___y_1091_ = v___y_1138_;
v___y_1092_ = v___y_1139_;
goto v___jp_1081_;
}
}
v___jp_1200_:
{
lean_object* v___x_1211_; uint8_t v___x_1212_; 
v___x_1211_ = lean_array_get(v___y_1207_, v___y_1202_, v___x_744_);
lean_inc(v___x_1211_);
v___x_1212_ = l_Lean_Syntax_isOfKind(v___x_1211_, v___x_1034_);
if (v___x_1212_ == 0)
{
lean_object* v___x_1213_; 
lean_dec(v___x_1211_);
lean_dec(v___y_1206_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1201_);
lean_dec(v_tk_837_);
v___x_1213_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1210_);
return v___x_1213_;
}
else
{
lean_object* v___x_1214_; uint8_t v___x_1215_; 
v___x_1214_ = l_Lean_Syntax_getArg(v___x_1211_, v___x_744_);
v___x_1215_ = l_Lean_Syntax_isNone(v___x_1214_);
if (v___x_1215_ == 0)
{
uint8_t v___x_1216_; 
lean_inc(v___x_1214_);
v___x_1216_ = l_Lean_Syntax_matchesNull(v___x_1214_, v___y_1204_);
if (v___x_1216_ == 0)
{
lean_object* v___x_1217_; 
lean_dec(v___x_1214_);
lean_dec(v___x_1211_);
lean_dec(v___y_1206_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1201_);
lean_dec(v_tk_837_);
v___x_1217_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1210_);
return v___x_1217_;
}
else
{
lean_object* v_h_x3f_1218_; lean_object* v___x_1219_; 
v_h_x3f_1218_ = l_Lean_Syntax_getArg(v___x_1214_, v___x_744_);
lean_dec(v___x_1214_);
v___x_1219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1219_, 0, v_h_x3f_1218_);
v___y_1130_ = v___y_1201_;
v___y_1131_ = v___y_1202_;
v___y_1132_ = v___y_1203_;
v___y_1133_ = v___x_1211_;
v___y_1134_ = v___y_1205_;
v___y_1135_ = v___y_1206_;
v___y_1136_ = v___y_1208_;
v_h_x3f_1137_ = v___x_1219_;
v___y_1138_ = v___y_1209_;
v___y_1139_ = v___y_1210_;
goto v___jp_1129_;
}
}
else
{
lean_object* v___x_1220_; 
lean_dec(v___x_1214_);
v___x_1220_ = lean_box(0);
v___y_1130_ = v___y_1201_;
v___y_1131_ = v___y_1202_;
v___y_1132_ = v___y_1203_;
v___y_1133_ = v___x_1211_;
v___y_1134_ = v___y_1205_;
v___y_1135_ = v___y_1206_;
v___y_1136_ = v___y_1208_;
v_h_x3f_1137_ = v___x_1220_;
v___y_1138_ = v___y_1209_;
v___y_1139_ = v___y_1210_;
goto v___jp_1129_;
}
}
}
v___jp_1221_:
{
lean_object* v___x_1229_; lean_object* v_body_1230_; lean_object* v_decls_1231_; lean_object* v_decls_1232_; lean_object* v___x_1233_; 
v___x_1229_ = lean_unsigned_to_nat(5u);
v_body_1230_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1229_);
lean_dec(v_stx_630_);
v_decls_1231_ = l_Lean_Syntax_getArgs(v___x_839_);
lean_dec(v___x_839_);
v_decls_1232_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_decls_1231_);
lean_dec_ref(v_decls_1231_);
v___x_1233_ = lean_box(0);
if (lean_obj_tag(v___y_1224_) == 1)
{
lean_object* v_val_1234_; lean_object* v___x_1235_; uint8_t v___x_1236_; 
v_val_1234_ = lean_ctor_get(v___y_1224_, 0);
v___x_1235_ = lean_array_get_size(v_decls_1232_);
v___x_1236_ = lean_nat_dec_lt(v___x_838_, v___x_1235_);
if (v___x_1236_ == 0)
{
v___y_1201_ = v_body_1230_;
v___y_1202_ = v_decls_1232_;
v___y_1203_ = v_dec_1226_;
v___y_1204_ = v___y_1223_;
v___y_1205_ = v___y_1222_;
v___y_1206_ = v___y_1224_;
v___y_1207_ = v___x_1233_;
v___y_1208_ = v___y_1225_;
v___y_1209_ = v___y_1227_;
v___y_1210_ = v___y_1228_;
goto v___jp_1200_;
}
else
{
lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1237_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__15));
v___x_1238_ = l_Lean_Macro_throwErrorAt___redArg(v_val_1234_, v___x_1237_, v___y_1227_, v___y_1228_);
if (lean_ptr_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 1);
lean_inc(v_a_1239_);
lean_dec_ref_known(v___x_1238_, 2);
v___y_1201_ = v_body_1230_;
v___y_1202_ = v_decls_1232_;
v___y_1203_ = v_dec_1226_;
v___y_1204_ = v___y_1223_;
v___y_1205_ = v___y_1222_;
v___y_1206_ = v___y_1224_;
v___y_1207_ = v___x_1233_;
v___y_1208_ = v___y_1225_;
v___y_1209_ = v___y_1227_;
v___y_1210_ = v_a_1239_;
goto v___jp_1200_;
}
else
{
lean_object* v_a_1240_; lean_object* v_a_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1248_; 
lean_dec_ref_known(v___y_1224_, 1);
lean_dec_ref(v_decls_1232_);
lean_dec(v_body_1230_);
lean_dec(v_dec_1226_);
lean_dec(v_tk_837_);
v_a_1240_ = lean_ctor_get(v___x_1238_, 0);
v_a_1241_ = lean_ctor_get(v___x_1238_, 1);
v_isSharedCheck_1248_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1248_ == 0)
{
v___x_1243_ = v___x_1238_;
v_isShared_1244_ = v_isSharedCheck_1248_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_a_1241_);
lean_inc(v_a_1240_);
lean_dec(v___x_1238_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1248_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1246_; 
if (v_isShared_1244_ == 0)
{
v___x_1246_ = v___x_1243_;
goto v_reusejp_1245_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v_a_1240_);
lean_ctor_set(v_reuseFailAlloc_1247_, 1, v_a_1241_);
v___x_1246_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1245_;
}
v_reusejp_1245_:
{
return v___x_1246_;
}
}
}
}
}
else
{
v___y_1201_ = v_body_1230_;
v___y_1202_ = v_decls_1232_;
v___y_1203_ = v_dec_1226_;
v___y_1204_ = v___y_1223_;
v___y_1205_ = v___y_1222_;
v___y_1206_ = v___y_1224_;
v___y_1207_ = v___x_1233_;
v___y_1208_ = v___y_1225_;
v___y_1209_ = v___y_1227_;
v___y_1210_ = v___y_1228_;
goto v___jp_1200_;
}
}
v___jp_1249_:
{
lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1256_ = l_Lean_Syntax_getArg(v_stx_630_, v___y_1252_);
v___x_1257_ = l_Lean_Syntax_isNone(v___x_1256_);
if (v___x_1257_ == 0)
{
uint8_t v___x_1258_; 
lean_inc(v___x_1256_);
v___x_1258_ = l_Lean_Syntax_matchesNull(v___x_1256_, v___x_838_);
if (v___x_1258_ == 0)
{
lean_object* v___x_1259_; 
lean_dec(v___x_1256_);
lean_dec(v_inv_1253_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1259_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1255_);
return v___x_1259_;
}
else
{
lean_object* v_dec_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v_dec_1260_ = l_Lean_Syntax_getArg(v___x_1256_, v___x_744_);
lean_dec(v___x_1256_);
v___x_1261_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__17));
lean_inc(v_dec_1260_);
v___x_1262_ = l_Lean_Syntax_isOfKind(v_dec_1260_, v___x_1261_);
if (v___x_1262_ == 0)
{
lean_object* v___x_1263_; 
lean_dec(v_dec_1260_);
lean_dec(v_inv_1253_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1263_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1255_);
return v___x_1263_;
}
else
{
lean_object* v___x_1264_; 
v___x_1264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1264_, 0, v_dec_1260_);
v___y_1222_ = v___y_1251_;
v___y_1223_ = v___y_1250_;
v___y_1224_ = v_inv_1253_;
v___y_1225_ = v___y_1252_;
v_dec_1226_ = v___x_1264_;
v___y_1227_ = v___y_1254_;
v___y_1228_ = v___y_1255_;
goto v___jp_1221_;
}
}
}
else
{
lean_object* v___x_1265_; 
lean_dec(v___x_1256_);
v___x_1265_ = lean_box(0);
v___y_1222_ = v___y_1251_;
v___y_1223_ = v___y_1250_;
v___y_1224_ = v_inv_1253_;
v___y_1225_ = v___y_1252_;
v_dec_1226_ = v___x_1265_;
v___y_1227_ = v___y_1254_;
v___y_1228_ = v___y_1255_;
goto v___jp_1221_;
}
}
v___jp_1266_:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; uint8_t v___x_1271_; 
v___x_1269_ = l_Lean_Syntax_getArg(v___x_1033_, v___x_838_);
lean_dec(v___x_1033_);
v___x_1270_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__21));
v___x_1271_ = l_Lean_Syntax_isOfKind(v___x_1269_, v___x_1270_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; uint8_t v___x_1275_; 
v___x_1272_ = lean_unsigned_to_nat(2u);
v___x_1273_ = lean_unsigned_to_nat(3u);
v___x_1274_ = l_Lean_Syntax_getArg(v_stx_630_, v___x_1272_);
v___x_1275_ = l_Lean_Syntax_isNone(v___x_1274_);
if (v___x_1275_ == 0)
{
uint8_t v___x_1276_; 
lean_inc(v___x_1274_);
v___x_1276_ = l_Lean_Syntax_matchesNull(v___x_1274_, v___x_838_);
if (v___x_1276_ == 0)
{
lean_object* v___x_1277_; 
lean_dec(v___x_1274_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1277_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1268_);
return v___x_1277_;
}
else
{
lean_object* v_inv_1278_; lean_object* v___x_1279_; uint8_t v___x_1280_; 
v_inv_1278_ = l_Lean_Syntax_getArg(v___x_1274_, v___x_744_);
lean_dec(v___x_1274_);
v___x_1279_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__19));
lean_inc(v_inv_1278_);
v___x_1280_ = l_Lean_Syntax_isOfKind(v_inv_1278_, v___x_1279_);
if (v___x_1280_ == 0)
{
lean_object* v___x_1281_; 
lean_dec(v_inv_1278_);
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1281_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1268_);
return v___x_1281_;
}
else
{
lean_object* v___x_1282_; 
v___x_1282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1282_, 0, v_inv_1278_);
v___y_1250_ = v___x_1272_;
v___y_1251_ = v___x_1271_;
v___y_1252_ = v___x_1273_;
v_inv_1253_ = v___x_1282_;
v___y_1254_ = v___y_1267_;
v___y_1255_ = v___y_1268_;
goto v___jp_1249_;
}
}
}
else
{
lean_object* v___x_1283_; 
lean_dec(v___x_1274_);
v___x_1283_ = lean_box(0);
v___y_1250_ = v___x_1272_;
v___y_1251_ = v___x_1271_;
v___y_1252_ = v___x_1273_;
v_inv_1253_ = v___x_1283_;
v___y_1254_ = v___y_1267_;
v___y_1255_ = v___y_1268_;
goto v___jp_1249_;
}
}
else
{
lean_object* v___x_1284_; 
lean_dec(v___x_839_);
lean_dec(v_tk_837_);
lean_dec(v_stx_630_);
v___x_1284_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1268_);
return v___x_1284_;
}
}
v___jp_1285_:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; 
lean_inc_ref(v___y_1292_);
v___x_1299_ = l_Array_append___redArg(v___y_1292_, v___y_1298_);
lean_dec_ref(v___y_1298_);
lean_inc_n(v___y_1290_, 2);
lean_inc_n(v___y_1297_, 4);
v___x_1300_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1300_, 0, v___y_1297_);
lean_ctor_set(v___x_1300_, 1, v___y_1290_);
lean_ctor_set(v___x_1300_, 2, v___x_1299_);
v___x_1301_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__5));
v___x_1302_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___y_1297_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = l_Lean_Syntax_node4(v___y_1297_, v___x_1034_, v___x_1300_, v___y_1287_, v___x_1302_, v___y_1289_);
v___x_1304_ = l_Lean_Syntax_node1(v___y_1297_, v___y_1290_, v___x_1303_);
if (lean_obj_tag(v___y_1296_) == 1)
{
lean_object* v_val_1305_; lean_object* v___x_1306_; 
v_val_1305_ = lean_ctor_get(v___y_1296_, 0);
lean_inc(v_val_1305_);
lean_dec_ref_known(v___y_1296_, 1);
v___x_1306_ = l_Array_mkArray1___redArg(v_val_1305_);
v___y_821_ = v___y_1286_;
v___y_822_ = v___y_1288_;
v___y_823_ = v___y_1290_;
v___y_824_ = v___x_1304_;
v___y_825_ = v___y_1291_;
v___y_826_ = v___y_1292_;
v___y_827_ = v___y_1295_;
v___y_828_ = v___y_1294_;
v___y_829_ = v___y_1293_;
v___y_830_ = v___y_1297_;
v___y_831_ = v___x_1306_;
goto v___jp_820_;
}
else
{
lean_object* v___x_1307_; 
lean_dec(v___y_1296_);
v___x_1307_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_821_ = v___y_1286_;
v___y_822_ = v___y_1288_;
v___y_823_ = v___y_1290_;
v___y_824_ = v___x_1304_;
v___y_825_ = v___y_1291_;
v___y_826_ = v___y_1292_;
v___y_827_ = v___y_1295_;
v___y_828_ = v___y_1294_;
v___y_829_ = v___y_1293_;
v___y_830_ = v___y_1297_;
v___y_831_ = v___x_1307_;
goto v___jp_820_;
}
}
v___jp_1309_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1320_ = lean_array_get_size(v___y_1313_);
v___x_1321_ = l_Array_toSubarray___redArg(v___y_1313_, v___x_838_, v___x_1320_);
lean_inc_ref(v___y_1310_);
v___x_1322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1322_, 0, v___y_1310_);
lean_ctor_set(v___x_1322_, 1, v_body_1317_);
v___x_1323_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg(v___x_1308_, v___x_1321_, v___x_1322_, v___y_1318_, v___y_1319_);
if (lean_ptr_tag(v___x_1323_) == 0)
{
lean_object* v_a_1324_; lean_object* v_a_1325_; lean_object* v_fst_1326_; lean_object* v_snd_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1346_; 
v_a_1324_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_a_1324_);
v_a_1325_ = lean_ctor_get(v___x_1323_, 1);
lean_inc(v_a_1325_);
lean_dec_ref_known(v___x_1323_, 2);
v_fst_1326_ = lean_ctor_get(v_a_1324_, 0);
v_snd_1327_ = lean_ctor_get(v_a_1324_, 1);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_a_1324_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1329_ = v_a_1324_;
v_isShared_1330_ = v_isSharedCheck_1346_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_snd_1327_);
lean_inc(v_fst_1326_);
lean_dec(v_a_1324_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1346_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v_ref_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1337_; 
v_ref_1331_ = lean_ctor_get(v___y_1318_, 5);
v___x_1332_ = l_Lean_SourceInfo_fromRef(v_ref_1331_, v___x_1308_);
v___x_1333_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__6));
v___x_1334_ = l_Lean_SourceInfo_fromRef(v_tk_837_, v___x_742_);
lean_dec(v_tk_837_);
v___x_1335_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__7));
if (v_isShared_1330_ == 0)
{
lean_ctor_set_tag(v___x_1329_, 2);
lean_ctor_set(v___x_1329_, 1, v___x_1335_);
lean_ctor_set(v___x_1329_, 0, v___x_1334_);
v___x_1337_ = v___x_1329_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1334_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v___x_1335_);
v___x_1337_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1338_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_1339_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
if (lean_obj_tag(v___y_1312_) == 1)
{
lean_object* v_val_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v_val_1340_ = lean_ctor_get(v___y_1312_, 0);
lean_inc(v_val_1340_);
lean_dec_ref_known(v___y_1312_, 1);
v___x_1341_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__8));
lean_inc(v___x_1332_);
v___x_1342_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1332_);
lean_ctor_set(v___x_1342_, 1, v___x_1341_);
v___x_1343_ = l_Array_mkArray2___redArg(v_val_1340_, v___x_1342_);
v___y_1286_ = v_snd_1327_;
v___y_1287_ = v_x_1316_;
v___y_1288_ = v_a_1325_;
v___y_1289_ = v___y_1311_;
v___y_1290_ = v___x_1338_;
v___y_1291_ = v_fst_1326_;
v___y_1292_ = v___x_1339_;
v___y_1293_ = v___x_1333_;
v___y_1294_ = v___x_1337_;
v___y_1295_ = v___y_1314_;
v___y_1296_ = v___y_1315_;
v___y_1297_ = v___x_1332_;
v___y_1298_ = v___x_1343_;
goto v___jp_1285_;
}
else
{
lean_object* v___x_1344_; 
lean_dec(v___y_1312_);
v___x_1344_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_1286_ = v_snd_1327_;
v___y_1287_ = v_x_1316_;
v___y_1288_ = v_a_1325_;
v___y_1289_ = v___y_1311_;
v___y_1290_ = v___x_1338_;
v___y_1291_ = v_fst_1326_;
v___y_1292_ = v___x_1339_;
v___y_1293_ = v___x_1333_;
v___y_1294_ = v___x_1337_;
v___y_1295_ = v___y_1314_;
v___y_1296_ = v___y_1315_;
v___y_1297_ = v___x_1332_;
v___y_1298_ = v___x_1344_;
goto v___jp_1285_;
}
}
}
}
else
{
lean_object* v_a_1347_; lean_object* v_a_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1355_; 
lean_dec(v_x_1316_);
lean_dec(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec(v_tk_837_);
v_a_1347_ = lean_ctor_get(v___x_1323_, 0);
v_a_1348_ = lean_ctor_get(v___x_1323_, 1);
v_isSharedCheck_1355_ = !lean_is_exclusive(v___x_1323_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1350_ = v___x_1323_;
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_a_1348_);
lean_inc(v_a_1347_);
lean_dec(v___x_1323_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1353_; 
if (v_isShared_1351_ == 0)
{
v___x_1353_ = v___x_1350_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_a_1347_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_a_1348_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
}
v___jp_1356_:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v_doElems_1368_; uint8_t v___x_1369_; 
v___x_1366_ = l_Lean_Syntax_getArg(v___y_1358_, v___x_838_);
v___x_1367_ = l_Lean_Syntax_getArg(v___y_1358_, v___y_1362_);
lean_dec(v___y_1358_);
v_doElems_1368_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
v___x_1369_ = l_Lean_Syntax_isIdent(v___x_1366_);
if (v___x_1369_ == 0)
{
lean_object* v___x_1370_; uint8_t v___x_1371_; 
v___x_1370_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__10));
lean_inc(v___x_1366_);
v___x_1371_ = l_Lean_Syntax_isOfKind(v___x_1366_, v___x_1370_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1372_; 
v___x_1372_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v___x_1366_, v___x_1371_, v___y_1364_, v___y_1365_);
if (lean_ptr_tag(v___x_1372_) == 0)
{
lean_object* v_a_1373_; lean_object* v_a_1374_; lean_object* v_ref_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; 
v_a_1373_ = lean_ctor_get(v___x_1372_, 0);
lean_inc_n(v_a_1373_, 2);
v_a_1374_ = lean_ctor_get(v___x_1372_, 1);
lean_inc(v_a_1374_);
lean_dec_ref_known(v___x_1372_, 2);
v_ref_1375_ = lean_ctor_get(v___y_1364_, 5);
v___x_1376_ = l_Lean_SourceInfo_fromRef(v_ref_1375_, v___x_1371_);
v___x_1377_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__3));
v___x_1378_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_1379_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__6));
v___x_1380_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__11));
v___x_1381_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30));
lean_inc_n(v___x_1376_, 15);
v___x_1382_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1382_, 0, v___x_1376_);
lean_ctor_set(v___x_1382_, 1, v___x_1381_);
v___x_1383_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_1384_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1376_);
lean_ctor_set(v___x_1384_, 1, v___x_1378_);
lean_ctor_set(v___x_1384_, 2, v___x_1383_);
v___x_1385_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__12));
lean_inc_ref_n(v___x_1384_, 4);
v___x_1386_ = l_Lean_Syntax_node2(v___x_1376_, v___x_1385_, v___x_1384_, v_a_1373_);
v___x_1387_ = l_Lean_Syntax_node1(v___x_1376_, v___x_1378_, v___x_1386_);
v___x_1388_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39));
v___x_1389_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___x_1376_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v___x_1390_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__13));
v___x_1391_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__14));
v___x_1392_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42));
v___x_1393_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1376_);
lean_ctor_set(v___x_1393_, 1, v___x_1392_);
v___x_1394_ = l_Lean_Syntax_node1(v___x_1376_, v___x_1378_, v___x_1366_);
v___x_1395_ = l_Lean_Syntax_node1(v___x_1376_, v___x_1378_, v___x_1394_);
v___x_1396_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_1397_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1397_, 0, v___x_1376_);
lean_ctor_set(v___x_1397_, 1, v___x_1396_);
v___x_1398_ = l_Lean_Syntax_node4(v___x_1376_, v___x_1391_, v___x_1393_, v___x_1395_, v___x_1397_, v___y_1357_);
v___x_1399_ = l_Lean_Syntax_node1(v___x_1376_, v___x_1378_, v___x_1398_);
v___x_1400_ = l_Lean_Syntax_node1(v___x_1376_, v___x_1390_, v___x_1399_);
v___x_1401_ = l_Lean_Syntax_node7(v___x_1376_, v___x_1380_, v___x_1382_, v___x_1384_, v___x_1384_, v___x_1384_, v___x_1387_, v___x_1389_, v___x_1400_);
v___x_1402_ = l_Lean_Syntax_node2(v___x_1376_, v___x_1379_, v___x_1401_, v___x_1384_);
v___x_1403_ = l_Lean_Syntax_node1(v___x_1376_, v___x_1378_, v___x_1402_);
v___x_1404_ = l_Lean_Syntax_node1(v___x_1376_, v___x_1377_, v___x_1403_);
v___y_1310_ = v_doElems_1368_;
v___y_1311_ = v___x_1367_;
v___y_1312_ = v_h_x3f_1363_;
v___y_1313_ = v___y_1359_;
v___y_1314_ = v___y_1360_;
v___y_1315_ = v___y_1361_;
v_x_1316_ = v_a_1373_;
v_body_1317_ = v___x_1404_;
v___y_1318_ = v___y_1364_;
v___y_1319_ = v_a_1374_;
goto v___jp_1309_;
}
else
{
lean_object* v_a_1405_; lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1413_; 
lean_dec(v___x_1367_);
lean_dec(v___x_1366_);
lean_dec(v_h_x3f_1363_);
lean_dec(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1357_);
lean_dec(v_tk_837_);
v_a_1405_ = lean_ctor_get(v___x_1372_, 0);
v_a_1406_ = lean_ctor_get(v___x_1372_, 1);
v_isSharedCheck_1413_ = !lean_is_exclusive(v___x_1372_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1408_ = v___x_1372_;
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_inc(v_a_1405_);
lean_dec(v___x_1372_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1411_; 
if (v_isShared_1409_ == 0)
{
v___x_1411_ = v___x_1408_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_a_1405_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v_a_1406_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
}
}
else
{
lean_object* v___x_1414_; 
v___x_1414_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v___x_1366_, v___x_1369_, v___y_1364_, v___y_1365_);
lean_dec(v___x_1366_);
if (lean_ptr_tag(v___x_1414_) == 0)
{
lean_object* v_a_1415_; lean_object* v_a_1416_; 
v_a_1415_ = lean_ctor_get(v___x_1414_, 0);
lean_inc(v_a_1415_);
v_a_1416_ = lean_ctor_get(v___x_1414_, 1);
lean_inc(v_a_1416_);
lean_dec_ref_known(v___x_1414_, 2);
v___y_1310_ = v_doElems_1368_;
v___y_1311_ = v___x_1367_;
v___y_1312_ = v_h_x3f_1363_;
v___y_1313_ = v___y_1359_;
v___y_1314_ = v___y_1360_;
v___y_1315_ = v___y_1361_;
v_x_1316_ = v_a_1415_;
v_body_1317_ = v___y_1357_;
v___y_1318_ = v___y_1364_;
v___y_1319_ = v_a_1416_;
goto v___jp_1309_;
}
else
{
lean_object* v_a_1417_; lean_object* v_a_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1425_; 
lean_dec(v___x_1367_);
lean_dec(v_h_x3f_1363_);
lean_dec(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v___y_1357_);
lean_dec(v_tk_837_);
v_a_1417_ = lean_ctor_get(v___x_1414_, 0);
v_a_1418_ = lean_ctor_get(v___x_1414_, 1);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___x_1414_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1420_ = v___x_1414_;
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_a_1418_);
lean_inc(v_a_1417_);
lean_dec(v___x_1414_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1423_; 
if (v_isShared_1421_ == 0)
{
v___x_1423_ = v___x_1420_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_a_1417_);
lean_ctor_set(v_reuseFailAlloc_1424_, 1, v_a_1418_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
}
}
else
{
v___y_1310_ = v_doElems_1368_;
v___y_1311_ = v___x_1367_;
v___y_1312_ = v_h_x3f_1363_;
v___y_1313_ = v___y_1359_;
v___y_1314_ = v___y_1360_;
v___y_1315_ = v___y_1361_;
v_x_1316_ = v___x_1366_;
v_body_1317_ = v___y_1357_;
v___y_1318_ = v___y_1364_;
v___y_1319_ = v___y_1365_;
goto v___jp_1309_;
}
}
}
v___jp_745_:
{
lean_object* v___x_757_; lean_object* v___x_758_; 
lean_inc_ref(v___y_748_);
v___x_757_ = l_Array_append___redArg(v___y_748_, v___y_756_);
lean_dec_ref(v___y_756_);
lean_inc(v___y_751_);
lean_inc(v___y_755_);
v___x_758_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_758_, 0, v___y_755_);
lean_ctor_set(v___x_758_, 1, v___y_751_);
lean_ctor_set(v___x_758_, 2, v___x_757_);
if (lean_obj_tag(v___y_746_) == 1)
{
lean_object* v_val_759_; lean_object* v___x_760_; 
v_val_759_ = lean_ctor_get(v___y_746_, 0);
lean_inc(v_val_759_);
lean_dec_ref_known(v___y_746_, 1);
v___x_760_ = l_Array_mkArray1___redArg(v_val_759_);
v___y_716_ = v___y_747_;
v___y_717_ = v___y_748_;
v___y_718_ = v___y_750_;
v___y_719_ = v___y_749_;
v___y_720_ = v___x_758_;
v___y_721_ = v___y_751_;
v___y_722_ = v___y_752_;
v___y_723_ = v___y_754_;
v___y_724_ = v___y_753_;
v___y_725_ = v___y_755_;
v___y_726_ = v___x_760_;
goto v___jp_715_;
}
else
{
lean_object* v___x_761_; 
lean_dec(v___y_746_);
v___x_761_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_716_ = v___y_747_;
v___y_717_ = v___y_748_;
v___y_718_ = v___y_750_;
v___y_719_ = v___y_749_;
v___y_720_ = v___x_758_;
v___y_721_ = v___y_751_;
v___y_722_ = v___y_752_;
v___y_723_ = v___y_754_;
v___y_724_ = v___y_753_;
v___y_725_ = v___y_755_;
v___y_726_ = v___x_761_;
goto v___jp_715_;
}
}
v___jp_762_:
{
lean_object* v___x_774_; lean_object* v___x_775_; 
lean_inc_ref(v___y_772_);
v___x_774_ = l_Array_append___redArg(v___y_772_, v___y_773_);
lean_dec_ref(v___y_773_);
lean_inc(v___y_764_);
lean_inc(v___y_766_);
v___x_775_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_775_, 0, v___y_766_);
lean_ctor_set(v___x_775_, 1, v___y_764_);
lean_ctor_set(v___x_775_, 2, v___x_774_);
if (lean_obj_tag(v___y_765_) == 1)
{
lean_object* v_val_776_; lean_object* v___x_777_; 
v_val_776_ = lean_ctor_get(v___y_765_, 0);
lean_inc(v_val_776_);
lean_dec_ref_known(v___y_765_, 1);
v___x_777_ = l_Array_mkArray1___redArg(v_val_776_);
v___y_689_ = v___x_775_;
v___y_690_ = v___y_763_;
v___y_691_ = v___y_764_;
v___y_692_ = v___y_766_;
v___y_693_ = v___y_767_;
v___y_694_ = v___y_768_;
v___y_695_ = v___y_770_;
v___y_696_ = v___y_769_;
v___y_697_ = v___y_771_;
v___y_698_ = v___y_772_;
v___y_699_ = v___x_777_;
goto v___jp_688_;
}
else
{
lean_object* v___x_778_; 
lean_dec(v___y_765_);
v___x_778_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_689_ = v___x_775_;
v___y_690_ = v___y_763_;
v___y_691_ = v___y_764_;
v___y_692_ = v___y_766_;
v___y_693_ = v___y_767_;
v___y_694_ = v___y_768_;
v___y_695_ = v___y_770_;
v___y_696_ = v___y_769_;
v___y_697_ = v___y_771_;
v___y_698_ = v___y_772_;
v___y_699_ = v___x_778_;
goto v___jp_688_;
}
}
v___jp_779_:
{
lean_object* v___x_791_; lean_object* v___x_792_; 
lean_inc_ref(v___y_782_);
v___x_791_ = l_Array_append___redArg(v___y_782_, v___y_790_);
lean_dec_ref(v___y_790_);
lean_inc(v___y_781_);
lean_inc(v___y_784_);
v___x_792_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_792_, 0, v___y_784_);
lean_ctor_set(v___x_792_, 1, v___y_781_);
lean_ctor_set(v___x_792_, 2, v___x_791_);
if (lean_obj_tag(v___y_783_) == 1)
{
lean_object* v_val_793_; lean_object* v___x_794_; 
v_val_793_ = lean_ctor_get(v___y_783_, 0);
lean_inc(v_val_793_);
lean_dec_ref_known(v___y_783_, 1);
v___x_794_ = l_Array_mkArray1___redArg(v_val_793_);
v___y_662_ = v___y_780_;
v___y_663_ = v___y_781_;
v___y_664_ = v___y_782_;
v___y_665_ = v___x_792_;
v___y_666_ = v___y_784_;
v___y_667_ = v___y_785_;
v___y_668_ = v___y_786_;
v___y_669_ = v___y_787_;
v___y_670_ = v___y_788_;
v___y_671_ = v___y_789_;
v___y_672_ = v___x_794_;
goto v___jp_661_;
}
else
{
lean_object* v___x_795_; 
lean_dec(v___y_783_);
v___x_795_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_662_ = v___y_780_;
v___y_663_ = v___y_781_;
v___y_664_ = v___y_782_;
v___y_665_ = v___x_792_;
v___y_666_ = v___y_784_;
v___y_667_ = v___y_785_;
v___y_668_ = v___y_786_;
v___y_669_ = v___y_787_;
v___y_670_ = v___y_788_;
v___y_671_ = v___y_789_;
v___y_672_ = v___x_795_;
goto v___jp_661_;
}
}
v___jp_796_:
{
lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
lean_inc_ref(v___y_802_);
v___x_811_ = l_Array_append___redArg(v___y_802_, v___y_810_);
lean_dec_ref(v___y_810_);
lean_inc_n(v___y_800_, 2);
lean_inc_n(v___y_803_, 4);
v___x_812_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_812_, 0, v___y_803_);
lean_ctor_set(v___x_812_, 1, v___y_800_);
lean_ctor_set(v___x_812_, 2, v___x_811_);
v___x_813_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__5));
v___x_814_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_814_, 0, v___y_803_);
lean_ctor_set(v___x_814_, 1, v___x_813_);
lean_inc(v___y_801_);
v___x_815_ = l_Lean_Syntax_node4(v___y_803_, v___y_801_, v___x_812_, v___y_808_, v___x_814_, v___y_806_);
v___x_816_ = l_Lean_Syntax_node1(v___y_803_, v___y_800_, v___x_815_);
if (lean_obj_tag(v___y_797_) == 1)
{
lean_object* v_val_817_; lean_object* v___x_818_; 
v_val_817_ = lean_ctor_get(v___y_797_, 0);
lean_inc(v_val_817_);
lean_dec_ref_known(v___y_797_, 1);
v___x_818_ = l_Array_mkArray1___redArg(v_val_817_);
v___y_780_ = v___y_799_;
v___y_781_ = v___y_800_;
v___y_782_ = v___y_802_;
v___y_783_ = v___y_804_;
v___y_784_ = v___y_803_;
v___y_785_ = v___y_805_;
v___y_786_ = v___x_816_;
v___y_787_ = v___y_798_;
v___y_788_ = v___y_807_;
v___y_789_ = v___y_809_;
v___y_790_ = v___x_818_;
goto v___jp_779_;
}
else
{
lean_object* v___x_819_; 
lean_dec(v___y_797_);
v___x_819_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_780_ = v___y_799_;
v___y_781_ = v___y_800_;
v___y_782_ = v___y_802_;
v___y_783_ = v___y_804_;
v___y_784_ = v___y_803_;
v___y_785_ = v___y_805_;
v___y_786_ = v___x_816_;
v___y_787_ = v___y_798_;
v___y_788_ = v___y_807_;
v___y_789_ = v___y_809_;
v___y_790_ = v___x_819_;
goto v___jp_779_;
}
}
v___jp_820_:
{
lean_object* v___x_832_; lean_object* v___x_833_; 
lean_inc_ref(v___y_826_);
v___x_832_ = l_Array_append___redArg(v___y_826_, v___y_831_);
lean_dec_ref(v___y_831_);
lean_inc(v___y_823_);
lean_inc(v___y_830_);
v___x_833_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_833_, 0, v___y_830_);
lean_ctor_set(v___x_833_, 1, v___y_823_);
lean_ctor_set(v___x_833_, 2, v___x_832_);
if (lean_obj_tag(v___y_827_) == 1)
{
lean_object* v_val_834_; lean_object* v___x_835_; 
v_val_834_ = lean_ctor_get(v___y_827_, 0);
lean_inc(v_val_834_);
lean_dec_ref_known(v___y_827_, 1);
v___x_835_ = l_Array_mkArray1___redArg(v_val_834_);
v___y_635_ = v___y_821_;
v___y_636_ = v___x_833_;
v___y_637_ = v___y_822_;
v___y_638_ = v___y_823_;
v___y_639_ = v___y_824_;
v___y_640_ = v___y_825_;
v___y_641_ = v___y_826_;
v___y_642_ = v___y_829_;
v___y_643_ = v___y_828_;
v___y_644_ = v___y_830_;
v___y_645_ = v___x_835_;
goto v___jp_634_;
}
else
{
lean_object* v___x_836_; 
lean_dec(v___y_827_);
v___x_836_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_635_ = v___y_821_;
v___y_636_ = v___x_833_;
v___y_637_ = v___y_822_;
v___y_638_ = v___y_823_;
v___y_639_ = v___y_824_;
v___y_640_ = v___y_825_;
v___y_641_ = v___y_826_;
v___y_642_ = v___y_829_;
v___y_643_ = v___y_828_;
v___y_644_ = v___y_830_;
v___y_645_ = v___x_836_;
goto v___jp_634_;
}
}
v___jp_841_:
{
lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_853_ = lean_array_get_size(v___y_845_);
v___x_854_ = l_Array_toSubarray___redArg(v___y_845_, v___x_838_, v___x_853_);
lean_inc_ref(v___y_846_);
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v___y_846_);
lean_ctor_set(v___x_855_, 1, v_body_850_);
v___x_856_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg(v___x_840_, v___x_854_, v___x_855_, v___y_851_, v___y_852_);
if (lean_ptr_tag(v___x_856_) == 0)
{
lean_object* v_a_857_; lean_object* v_a_858_; lean_object* v_fst_859_; lean_object* v_snd_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_879_; 
v_a_857_ = lean_ctor_get(v___x_856_, 0);
lean_inc(v_a_857_);
v_a_858_ = lean_ctor_get(v___x_856_, 1);
lean_inc(v_a_858_);
lean_dec_ref_known(v___x_856_, 2);
v_fst_859_ = lean_ctor_get(v_a_857_, 0);
v_snd_860_ = lean_ctor_get(v_a_857_, 1);
v_isSharedCheck_879_ = !lean_is_exclusive(v_a_857_);
if (v_isSharedCheck_879_ == 0)
{
v___x_862_ = v_a_857_;
v_isShared_863_ = v_isSharedCheck_879_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_snd_860_);
lean_inc(v_fst_859_);
lean_dec(v_a_857_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_879_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
lean_object* v_ref_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_870_; 
v_ref_864_ = lean_ctor_get(v___y_851_, 5);
v___x_865_ = l_Lean_SourceInfo_fromRef(v_ref_864_, v___x_840_);
v___x_866_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__6));
v___x_867_ = l_Lean_SourceInfo_fromRef(v_tk_837_, v___x_742_);
lean_dec(v_tk_837_);
v___x_868_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__7));
if (v_isShared_863_ == 0)
{
lean_ctor_set_tag(v___x_862_, 2);
lean_ctor_set(v___x_862_, 1, v___x_868_);
lean_ctor_set(v___x_862_, 0, v___x_867_);
v___x_870_ = v___x_862_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_867_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v___x_868_);
v___x_870_ = v_reuseFailAlloc_878_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_871_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_872_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
if (lean_obj_tag(v___y_848_) == 1)
{
lean_object* v_val_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v_val_873_ = lean_ctor_get(v___y_848_, 0);
lean_inc(v_val_873_);
lean_dec_ref_known(v___y_848_, 1);
v___x_874_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__8));
lean_inc(v___x_865_);
v___x_875_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_875_, 0, v___x_865_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
v___x_876_ = l_Array_mkArray2___redArg(v_val_873_, v___x_875_);
v___y_797_ = v___y_843_;
v___y_798_ = v_a_858_;
v___y_799_ = v_snd_860_;
v___y_800_ = v___x_871_;
v___y_801_ = v___y_842_;
v___y_802_ = v___x_872_;
v___y_803_ = v___x_865_;
v___y_804_ = v___y_844_;
v___y_805_ = v___x_866_;
v___y_806_ = v___y_847_;
v___y_807_ = v_fst_859_;
v___y_808_ = v_x_849_;
v___y_809_ = v___x_870_;
v___y_810_ = v___x_876_;
goto v___jp_796_;
}
else
{
lean_object* v___x_877_; 
lean_dec(v___y_848_);
v___x_877_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__4));
v___y_797_ = v___y_843_;
v___y_798_ = v_a_858_;
v___y_799_ = v_snd_860_;
v___y_800_ = v___x_871_;
v___y_801_ = v___y_842_;
v___y_802_ = v___x_872_;
v___y_803_ = v___x_865_;
v___y_804_ = v___y_844_;
v___y_805_ = v___x_866_;
v___y_806_ = v___y_847_;
v___y_807_ = v_fst_859_;
v___y_808_ = v_x_849_;
v___y_809_ = v___x_870_;
v___y_810_ = v___x_877_;
goto v___jp_796_;
}
}
}
}
else
{
lean_object* v_a_880_; lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_888_; 
lean_dec(v_x_849_);
lean_dec(v___y_848_);
lean_dec(v___y_847_);
lean_dec(v___y_844_);
lean_dec(v___y_843_);
lean_dec(v_tk_837_);
v_a_880_ = lean_ctor_get(v___x_856_, 0);
v_a_881_ = lean_ctor_get(v___x_856_, 1);
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_856_);
if (v_isSharedCheck_888_ == 0)
{
v___x_883_ = v___x_856_;
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_inc(v_a_880_);
lean_dec(v___x_856_);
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
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_880_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v_a_881_);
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
v___jp_889_:
{
lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v_doElems_902_; uint8_t v___x_903_; 
v___x_900_ = l_Lean_Syntax_getArg(v___y_895_, v___x_838_);
v___x_901_ = l_Lean_Syntax_getArg(v___y_895_, v___y_890_);
lean_dec(v___y_895_);
v_doElems_902_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
v___x_903_ = l_Lean_Syntax_isIdent(v___x_900_);
if (v___x_903_ == 0)
{
lean_object* v___x_904_; uint8_t v___x_905_; 
v___x_904_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__10));
lean_inc(v___x_900_);
v___x_905_ = l_Lean_Syntax_isOfKind(v___x_900_, v___x_904_);
if (v___x_905_ == 0)
{
lean_object* v___x_906_; 
v___x_906_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v___x_900_, v___x_905_, v___y_898_, v___y_899_);
if (lean_ptr_tag(v___x_906_) == 0)
{
lean_object* v_a_907_; lean_object* v_a_908_; lean_object* v_ref_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; 
v_a_907_ = lean_ctor_get(v___x_906_, 0);
lean_inc_n(v_a_907_, 2);
v_a_908_ = lean_ctor_get(v___x_906_, 1);
lean_inc(v_a_908_);
lean_dec_ref_known(v___x_906_, 2);
v_ref_909_ = lean_ctor_get(v___y_898_, 5);
v___x_910_ = l_Lean_SourceInfo_fromRef(v_ref_909_, v___x_905_);
v___x_911_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__3));
v___x_912_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_913_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__6));
v___x_914_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__11));
v___x_915_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30));
lean_inc_n(v___x_910_, 15);
v___x_916_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_916_, 0, v___x_910_);
lean_ctor_set(v___x_916_, 1, v___x_915_);
v___x_917_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_918_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_918_, 0, v___x_910_);
lean_ctor_set(v___x_918_, 1, v___x_912_);
lean_ctor_set(v___x_918_, 2, v___x_917_);
v___x_919_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__12));
lean_inc_ref_n(v___x_918_, 4);
v___x_920_ = l_Lean_Syntax_node2(v___x_910_, v___x_919_, v___x_918_, v_a_907_);
v___x_921_ = l_Lean_Syntax_node1(v___x_910_, v___x_912_, v___x_920_);
v___x_922_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39));
v___x_923_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_910_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v___x_924_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__13));
v___x_925_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__14));
v___x_926_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42));
v___x_927_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_927_, 0, v___x_910_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v___x_928_ = l_Lean_Syntax_node1(v___x_910_, v___x_912_, v___x_900_);
v___x_929_ = l_Lean_Syntax_node1(v___x_910_, v___x_912_, v___x_928_);
v___x_930_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_931_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_910_);
lean_ctor_set(v___x_931_, 1, v___x_930_);
v___x_932_ = l_Lean_Syntax_node4(v___x_910_, v___x_925_, v___x_927_, v___x_929_, v___x_931_, v___y_896_);
v___x_933_ = l_Lean_Syntax_node1(v___x_910_, v___x_912_, v___x_932_);
v___x_934_ = l_Lean_Syntax_node1(v___x_910_, v___x_924_, v___x_933_);
v___x_935_ = l_Lean_Syntax_node7(v___x_910_, v___x_914_, v___x_916_, v___x_918_, v___x_918_, v___x_918_, v___x_921_, v___x_923_, v___x_934_);
v___x_936_ = l_Lean_Syntax_node2(v___x_910_, v___x_913_, v___x_935_, v___x_918_);
v___x_937_ = l_Lean_Syntax_node1(v___x_910_, v___x_912_, v___x_936_);
v___x_938_ = l_Lean_Syntax_node1(v___x_910_, v___x_911_, v___x_937_);
v___y_842_ = v___y_892_;
v___y_843_ = v___y_891_;
v___y_844_ = v___y_893_;
v___y_845_ = v___y_894_;
v___y_846_ = v_doElems_902_;
v___y_847_ = v___x_901_;
v___y_848_ = v_h_x3f_897_;
v_x_849_ = v_a_907_;
v_body_850_ = v___x_938_;
v___y_851_ = v___y_898_;
v___y_852_ = v_a_908_;
goto v___jp_841_;
}
else
{
lean_object* v_a_939_; lean_object* v_a_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_947_; 
lean_dec(v___x_901_);
lean_dec(v___x_900_);
lean_dec(v_h_x3f_897_);
lean_dec(v___y_896_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec(v___y_891_);
lean_dec(v_tk_837_);
v_a_939_ = lean_ctor_get(v___x_906_, 0);
v_a_940_ = lean_ctor_get(v___x_906_, 1);
v_isSharedCheck_947_ = !lean_is_exclusive(v___x_906_);
if (v_isSharedCheck_947_ == 0)
{
v___x_942_ = v___x_906_;
v_isShared_943_ = v_isSharedCheck_947_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_a_940_);
lean_inc(v_a_939_);
lean_dec(v___x_906_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_947_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v___x_945_; 
if (v_isShared_943_ == 0)
{
v___x_945_ = v___x_942_;
goto v_reusejp_944_;
}
else
{
lean_object* v_reuseFailAlloc_946_; 
v_reuseFailAlloc_946_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_946_, 0, v_a_939_);
lean_ctor_set(v_reuseFailAlloc_946_, 1, v_a_940_);
v___x_945_ = v_reuseFailAlloc_946_;
goto v_reusejp_944_;
}
v_reusejp_944_:
{
return v___x_945_;
}
}
}
}
else
{
lean_object* v___x_948_; 
v___x_948_ = l_Lean_Elab_Term_mkFreshIdent___at___00Lean_Elab_Do_expandDoFor_spec__1(v___x_900_, v___x_903_, v___y_898_, v___y_899_);
lean_dec(v___x_900_);
if (lean_ptr_tag(v___x_948_) == 0)
{
lean_object* v_a_949_; lean_object* v_a_950_; 
v_a_949_ = lean_ctor_get(v___x_948_, 0);
lean_inc(v_a_949_);
v_a_950_ = lean_ctor_get(v___x_948_, 1);
lean_inc(v_a_950_);
lean_dec_ref_known(v___x_948_, 2);
v___y_842_ = v___y_892_;
v___y_843_ = v___y_891_;
v___y_844_ = v___y_893_;
v___y_845_ = v___y_894_;
v___y_846_ = v_doElems_902_;
v___y_847_ = v___x_901_;
v___y_848_ = v_h_x3f_897_;
v_x_849_ = v_a_949_;
v_body_850_ = v___y_896_;
v___y_851_ = v___y_898_;
v___y_852_ = v_a_950_;
goto v___jp_841_;
}
else
{
lean_object* v_a_951_; lean_object* v_a_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_959_; 
lean_dec(v___x_901_);
lean_dec(v_h_x3f_897_);
lean_dec(v___y_896_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec(v___y_891_);
lean_dec(v_tk_837_);
v_a_951_ = lean_ctor_get(v___x_948_, 0);
v_a_952_ = lean_ctor_get(v___x_948_, 1);
v_isSharedCheck_959_ = !lean_is_exclusive(v___x_948_);
if (v_isSharedCheck_959_ == 0)
{
v___x_954_ = v___x_948_;
v_isShared_955_ = v_isSharedCheck_959_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_a_952_);
lean_inc(v_a_951_);
lean_dec(v___x_948_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_959_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_957_; 
if (v_isShared_955_ == 0)
{
v___x_957_ = v___x_954_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v_a_951_);
lean_ctor_set(v_reuseFailAlloc_958_, 1, v_a_952_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
}
}
else
{
v___y_842_ = v___y_892_;
v___y_843_ = v___y_891_;
v___y_844_ = v___y_893_;
v___y_845_ = v___y_894_;
v___y_846_ = v_doElems_902_;
v___y_847_ = v___x_901_;
v___y_848_ = v_h_x3f_897_;
v_x_849_ = v___x_900_;
v_body_850_ = v___y_896_;
v___y_851_ = v___y_898_;
v___y_852_ = v___y_899_;
goto v___jp_841_;
}
}
}
v___jp_634_:
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
lean_inc_ref_n(v___y_641_, 3);
v___x_646_ = l_Array_append___redArg(v___y_641_, v___y_645_);
lean_dec_ref(v___y_645_);
lean_inc_n(v___y_638_, 3);
lean_inc_n(v___y_644_, 7);
v___x_647_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_647_, 0, v___y_644_);
lean_ctor_set(v___x_647_, 1, v___y_638_);
lean_ctor_set(v___x_647_, 2, v___x_646_);
v___x_648_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76));
v___x_649_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_649_, 0, v___y_644_);
lean_ctor_set(v___x_649_, 1, v___x_648_);
lean_inc_ref(v___x_649_);
v___x_650_ = l_Lean_Syntax_node6(v___y_644_, v___x_633_, v___y_643_, v___y_639_, v___y_636_, v___x_647_, v___x_649_, v___y_635_);
v___x_651_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_651_, 0, v___y_644_);
lean_ctor_set(v___x_651_, 1, v___y_638_);
lean_ctor_set(v___x_651_, 2, v___y_641_);
lean_inc(v___y_642_);
v___x_652_ = l_Lean_Syntax_node2(v___y_644_, v___y_642_, v___x_650_, v___x_651_);
v___x_653_ = lean_array_push(v___y_640_, v___x_652_);
v___x_654_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__2));
v___x_655_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__3));
v___x_656_ = l_Array_append___redArg(v___y_641_, v___x_653_);
lean_dec_ref(v___x_653_);
v___x_657_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_657_, 0, v___y_644_);
lean_ctor_set(v___x_657_, 1, v___y_638_);
lean_ctor_set(v___x_657_, 2, v___x_656_);
v___x_658_ = l_Lean_Syntax_node1(v___y_644_, v___x_655_, v___x_657_);
v___x_659_ = l_Lean_Syntax_node2(v___y_644_, v___x_654_, v___x_649_, v___x_658_);
v___x_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_660_, 0, v___x_659_);
lean_ctor_set(v___x_660_, 1, v___y_637_);
return v___x_660_;
}
v___jp_661_:
{
lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
lean_inc_ref_n(v___y_664_, 3);
v___x_673_ = l_Array_append___redArg(v___y_664_, v___y_672_);
lean_dec_ref(v___y_672_);
lean_inc_n(v___y_663_, 3);
lean_inc_n(v___y_666_, 7);
v___x_674_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_674_, 0, v___y_666_);
lean_ctor_set(v___x_674_, 1, v___y_663_);
lean_ctor_set(v___x_674_, 2, v___x_673_);
v___x_675_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76));
v___x_676_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_676_, 0, v___y_666_);
lean_ctor_set(v___x_676_, 1, v___x_675_);
lean_inc_ref(v___x_676_);
v___x_677_ = l_Lean_Syntax_node6(v___y_666_, v___x_633_, v___y_671_, v___y_668_, v___y_665_, v___x_674_, v___x_676_, v___y_662_);
v___x_678_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_678_, 0, v___y_666_);
lean_ctor_set(v___x_678_, 1, v___y_663_);
lean_ctor_set(v___x_678_, 2, v___y_664_);
lean_inc(v___y_667_);
v___x_679_ = l_Lean_Syntax_node2(v___y_666_, v___y_667_, v___x_677_, v___x_678_);
v___x_680_ = lean_array_push(v___y_670_, v___x_679_);
v___x_681_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__2));
v___x_682_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__3));
v___x_683_ = l_Array_append___redArg(v___y_664_, v___x_680_);
lean_dec_ref(v___x_680_);
v___x_684_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_684_, 0, v___y_666_);
lean_ctor_set(v___x_684_, 1, v___y_663_);
lean_ctor_set(v___x_684_, 2, v___x_683_);
v___x_685_ = l_Lean_Syntax_node1(v___y_666_, v___x_682_, v___x_684_);
v___x_686_ = l_Lean_Syntax_node2(v___y_666_, v___x_681_, v___x_676_, v___x_685_);
v___x_687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_687_, 0, v___x_686_);
lean_ctor_set(v___x_687_, 1, v___y_669_);
return v___x_687_;
}
v___jp_688_:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
lean_inc_ref_n(v___y_698_, 3);
v___x_700_ = l_Array_append___redArg(v___y_698_, v___y_699_);
lean_dec_ref(v___y_699_);
lean_inc_n(v___y_691_, 3);
lean_inc_n(v___y_692_, 7);
v___x_701_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_701_, 0, v___y_692_);
lean_ctor_set(v___x_701_, 1, v___y_691_);
lean_ctor_set(v___x_701_, 2, v___x_700_);
v___x_702_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76));
v___x_703_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_703_, 0, v___y_692_);
lean_ctor_set(v___x_703_, 1, v___x_702_);
lean_inc_ref(v___x_703_);
v___x_704_ = l_Lean_Syntax_node6(v___y_692_, v___x_633_, v___y_694_, v___y_696_, v___y_689_, v___x_701_, v___x_703_, v___y_695_);
v___x_705_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_705_, 0, v___y_692_);
lean_ctor_set(v___x_705_, 1, v___y_691_);
lean_ctor_set(v___x_705_, 2, v___y_698_);
lean_inc(v___y_693_);
v___x_706_ = l_Lean_Syntax_node2(v___y_692_, v___y_693_, v___x_704_, v___x_705_);
v___x_707_ = lean_array_push(v___y_690_, v___x_706_);
v___x_708_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__2));
v___x_709_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__3));
v___x_710_ = l_Array_append___redArg(v___y_698_, v___x_707_);
lean_dec_ref(v___x_707_);
v___x_711_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_711_, 0, v___y_692_);
lean_ctor_set(v___x_711_, 1, v___y_691_);
lean_ctor_set(v___x_711_, 2, v___x_710_);
v___x_712_ = l_Lean_Syntax_node1(v___y_692_, v___x_709_, v___x_711_);
v___x_713_ = l_Lean_Syntax_node2(v___y_692_, v___x_708_, v___x_703_, v___x_712_);
v___x_714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
lean_ctor_set(v___x_714_, 1, v___y_697_);
return v___x_714_;
}
v___jp_715_:
{
lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; 
lean_inc_ref_n(v___y_717_, 3);
v___x_727_ = l_Array_append___redArg(v___y_717_, v___y_726_);
lean_dec_ref(v___y_726_);
lean_inc_n(v___y_721_, 3);
lean_inc_n(v___y_725_, 7);
v___x_728_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_728_, 0, v___y_725_);
lean_ctor_set(v___x_728_, 1, v___y_721_);
lean_ctor_set(v___x_728_, 2, v___x_727_);
v___x_729_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76));
v___x_730_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_730_, 0, v___y_725_);
lean_ctor_set(v___x_730_, 1, v___x_729_);
lean_inc_ref(v___x_730_);
v___x_731_ = l_Lean_Syntax_node6(v___y_725_, v___x_633_, v___y_724_, v___y_716_, v___y_720_, v___x_728_, v___x_730_, v___y_722_);
v___x_732_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_732_, 0, v___y_725_);
lean_ctor_set(v___x_732_, 1, v___y_721_);
lean_ctor_set(v___x_732_, 2, v___y_717_);
lean_inc(v___y_719_);
v___x_733_ = l_Lean_Syntax_node2(v___y_725_, v___y_719_, v___x_731_, v___x_732_);
v___x_734_ = lean_array_push(v___y_718_, v___x_733_);
v___x_735_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__2));
v___x_736_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__3));
v___x_737_ = l_Array_append___redArg(v___y_717_, v___x_734_);
lean_dec_ref(v___x_734_);
v___x_738_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_738_, 0, v___y_725_);
lean_ctor_set(v___x_738_, 1, v___y_721_);
lean_ctor_set(v___x_738_, 2, v___x_737_);
v___x_739_ = l_Lean_Syntax_node1(v___y_725_, v___x_736_, v___x_738_);
v___x_740_ = l_Lean_Syntax_node2(v___y_725_, v___x_735_, v___x_730_, v___x_739_);
v___x_741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_741_, 0, v___x_740_);
lean_ctor_set(v___x_741_, 1, v___y_723_);
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_expandDoFor___boxed(lean_object* v_stx_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_){
_start:
{
lean_object* v_res_1688_; 
v_res_1688_ = l_Lean_Elab_Do_expandDoFor(v_stx_1685_, v_a_1686_, v_a_1687_);
lean_dec_ref(v_a_1686_);
return v_res_1688_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0(uint8_t v___x_1689_, lean_object* v_inst_1690_, lean_object* v_R_1691_, lean_object* v_a_1692_, lean_object* v_b_1693_, lean_object* v_c_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v___x_1697_; 
v___x_1697_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg(v___x_1689_, v_a_1692_, v_b_1693_, v___y_1695_, v___y_1696_);
return v___x_1697_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___boxed(lean_object* v___x_1698_, lean_object* v_inst_1699_, lean_object* v_R_1700_, lean_object* v_a_1701_, lean_object* v_b_1702_, lean_object* v_c_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
uint8_t v___x_107510__boxed_1706_; lean_object* v_res_1707_; 
v___x_107510__boxed_1706_ = lean_unbox(v___x_1698_);
v_res_1707_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0(v___x_107510__boxed_1706_, v_inst_1699_, v_R_1700_, v_a_1701_, v_b_1702_, v_c_1703_, v___y_1704_, v___y_1705_);
lean_dec_ref(v___y_1704_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__0(lean_object* v_____do__lift_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_){
_start:
{
uint8_t v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1711_ = 0;
v___x_1712_ = l_Lean_SourceInfo_fromRef(v_____do__lift_1708_, v___x_1711_);
v___x_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1712_);
lean_ctor_set(v___x_1713_, 1, v___y_1710_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__0___boxed(lean_object* v_____do__lift_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_){
_start:
{
lean_object* v_res_1717_; 
v_res_1717_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__0(v_____do__lift_1714_, v___y_1715_, v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v_____do__lift_1714_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__1(lean_object* v___x_1718_, lean_object* v___x_1719_, lean_object* v___x_1720_, lean_object* v___x_1721_, lean_object* v___x_1722_, lean_object* v___x_1723_, lean_object* v___f_1724_, lean_object* v_fst_1725_, lean_object* v___x_1726_, lean_object* v_snd_1727_, lean_object* v_x_1728_, lean_object* v_h_x3f_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___y_1735_; 
v___x_1732_ = l_Lean_Syntax_getArg(v___x_1718_, v___x_1719_);
v___x_1733_ = l_Lean_Syntax_getArg(v___x_1718_, v___x_1720_);
if (lean_obj_tag(v_h_x3f_1729_) == 1)
{
lean_object* v_val_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; 
v_val_1954_ = lean_ctor_get(v_h_x3f_1729_, 0);
v___x_1955_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__77));
v___x_1956_ = l_Lean_Macro_throwErrorAt___redArg(v_val_1954_, v___x_1955_, v___y_1730_, v___y_1731_);
if (lean_ptr_tag(v___x_1956_) == 0)
{
lean_object* v_a_1957_; 
v_a_1957_ = lean_ctor_get(v___x_1956_, 1);
lean_inc(v_a_1957_);
lean_dec_ref_known(v___x_1956_, 2);
v___y_1735_ = v_a_1957_;
goto v___jp_1734_;
}
else
{
lean_object* v_a_1958_; lean_object* v_a_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1966_; 
lean_dec(v___x_1733_);
lean_dec(v___x_1732_);
lean_dec(v_snd_1727_);
lean_dec_ref(v___x_1726_);
lean_dec(v_fst_1725_);
lean_dec_ref(v___f_1724_);
lean_dec_ref(v___x_1723_);
lean_dec_ref(v___x_1722_);
lean_dec_ref(v___x_1721_);
v_a_1958_ = lean_ctor_get(v___x_1956_, 0);
v_a_1959_ = lean_ctor_get(v___x_1956_, 1);
v_isSharedCheck_1966_ = !lean_is_exclusive(v___x_1956_);
if (v_isSharedCheck_1966_ == 0)
{
v___x_1961_ = v___x_1956_;
v_isShared_1962_ = v_isSharedCheck_1966_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_a_1959_);
lean_inc(v_a_1958_);
lean_dec(v___x_1956_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1966_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v___x_1964_; 
if (v_isShared_1962_ == 0)
{
v___x_1964_ = v___x_1961_;
goto v_reusejp_1963_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v_a_1958_);
lean_ctor_set(v_reuseFailAlloc_1965_, 1, v_a_1959_);
v___x_1964_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1963_;
}
v_reusejp_1963_:
{
return v___x_1964_;
}
}
}
}
else
{
v___y_1735_ = v___y_1731_;
goto v___jp_1734_;
}
v___jp_1734_:
{
lean_object* v_quotContext_1736_; lean_object* v_currMacroScope_1737_; lean_object* v_ref_1738_; lean_object* v_ref_1739_; uint8_t v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v_macroScope_1762_; lean_object* v_traceMsgs_1763_; lean_object* v_expandedMacroDecls_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1953_; 
v_quotContext_1736_ = lean_ctor_get(v___y_1730_, 1);
v_currMacroScope_1737_ = lean_ctor_get(v___y_1730_, 2);
v_ref_1738_ = lean_ctor_get(v___y_1730_, 5);
v_ref_1739_ = l_Lean_replaceRef(v___x_1733_, v_ref_1738_);
v___x_1740_ = 0;
v___x_1741_ = l_Lean_SourceInfo_fromRef(v_ref_1739_, v___x_1740_);
lean_dec(v_ref_1739_);
v___x_1742_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__0));
lean_inc_ref_n(v___x_1723_, 3);
lean_inc_ref_n(v___x_1722_, 3);
lean_inc_ref_n(v___x_1721_, 3);
v___x_1743_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1742_);
v___x_1744_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__1));
v___x_1745_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1744_);
v___x_1746_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__2));
lean_inc_n(v___x_1741_, 6);
v___x_1747_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1741_);
lean_ctor_set(v___x_1747_, 1, v___x_1746_);
v___x_1748_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__4);
v___x_1749_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__7));
lean_inc(v_currMacroScope_1737_);
lean_inc(v_quotContext_1736_);
v___x_1750_ = l_Lean_addMacroScope(v_quotContext_1736_, v___x_1749_, v_currMacroScope_1737_);
v___x_1751_ = lean_box(0);
v___x_1752_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__11));
v___x_1753_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1753_, 0, v___x_1741_);
lean_ctor_set(v___x_1753_, 1, v___x_1748_);
lean_ctor_set(v___x_1753_, 2, v___x_1750_);
lean_ctor_set(v___x_1753_, 3, v___x_1752_);
lean_inc(v___x_1745_);
v___x_1754_ = l_Lean_Syntax_node2(v___x_1741_, v___x_1745_, v___x_1747_, v___x_1753_);
v___x_1755_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_1756_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__14));
v___x_1757_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1756_);
v___x_1758_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15));
v___x_1759_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1741_);
lean_ctor_set(v___x_1759_, 1, v___x_1758_);
lean_inc(v___x_1757_);
v___x_1760_ = l_Lean_Syntax_node1(v___x_1741_, v___x_1757_, v___x_1759_);
lean_inc(v___x_1733_);
lean_inc_n(v___x_1760_, 2);
v___x_1761_ = l_Lean_Syntax_node4(v___x_1741_, v___x_1755_, v___x_1760_, v___x_1760_, v___x_1760_, v___x_1733_);
v_macroScope_1762_ = lean_ctor_get(v___y_1735_, 0);
v_traceMsgs_1763_ = lean_ctor_get(v___y_1735_, 1);
v_expandedMacroDecls_1764_ = lean_ctor_get(v___y_1735_, 2);
v_isSharedCheck_1953_ = !lean_is_exclusive(v___y_1735_);
if (v_isSharedCheck_1953_ == 0)
{
v___x_1766_ = v___y_1735_;
v_isShared_1767_ = v_isSharedCheck_1953_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_expandedMacroDecls_1764_);
lean_inc(v_traceMsgs_1763_);
lean_inc(v_macroScope_1762_);
lean_dec(v___y_1735_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1953_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1768_; lean_object* v___x_1770_; 
v___x_1768_ = lean_nat_add(v_macroScope_1762_, v___x_1719_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 0, v___x_1768_);
v___x_1770_ = v___x_1766_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1952_, 1, v_traceMsgs_1763_);
lean_ctor_set(v_reuseFailAlloc_1952_, 2, v_expandedMacroDecls_1764_);
v___x_1770_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
lean_object* v___x_1771_; 
lean_inc_ref(v___f_1724_);
lean_inc_ref(v___y_1730_);
lean_inc(v_ref_1738_);
v___x_1771_ = lean_apply_3(v___f_1724_, v_ref_1738_, v___y_1730_, v___x_1770_);
if (lean_ptr_tag(v___x_1771_) == 0)
{
lean_object* v_a_1772_; lean_object* v_a_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
v_a_1772_ = lean_ctor_get(v___x_1771_, 0);
lean_inc_n(v_a_1772_, 9);
v_a_1773_ = lean_ctor_get(v___x_1771_, 1);
lean_inc(v_a_1773_);
lean_dec_ref_known(v___x_1771_, 2);
lean_inc(v___x_1743_);
v___x_1774_ = l_Lean_Syntax_node2(v___x_1741_, v___x_1743_, v___x_1754_, v___x_1761_);
v___x_1775_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__17));
lean_inc(v_quotContext_1736_);
v___x_1776_ = l_Lean_addMacroScope(v_quotContext_1736_, v___x_1775_, v_macroScope_1762_);
v___x_1777_ = l_Lean_mkIdentFrom(v___x_1733_, v___x_1776_, v___x_1740_);
lean_dec(v___x_1733_);
v___x_1778_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__18));
lean_inc_ref_n(v___x_1723_, 6);
lean_inc_ref_n(v___x_1722_, 6);
lean_inc_ref_n(v___x_1721_, 6);
v___x_1779_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1778_);
v___x_1780_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__19));
v___x_1781_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1780_);
v___x_1782_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__20));
v___x_1783_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1783_, 0, v_a_1772_);
lean_ctor_set(v___x_1783_, 1, v___x_1782_);
v___x_1784_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__21));
v___x_1785_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1785_, 0, v_a_1772_);
lean_ctor_set(v___x_1785_, 1, v___x_1784_);
v___x_1786_ = l_Lean_Syntax_node1(v_a_1772_, v___x_1755_, v___x_1785_);
v___x_1787_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__22));
v___x_1788_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1787_);
v___x_1789_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_1790_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1790_, 0, v_a_1772_);
lean_ctor_set(v___x_1790_, 1, v___x_1755_);
lean_ctor_set(v___x_1790_, 2, v___x_1789_);
lean_inc_ref_n(v___x_1790_, 3);
v___x_1791_ = l_Lean_Syntax_node1(v_a_1772_, v___x_1788_, v___x_1790_);
v___x_1792_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__24));
v___x_1793_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1792_);
v___x_1794_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__25));
v___x_1795_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1794_);
v___x_1796_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__26));
v___x_1797_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1796_);
lean_inc(v___x_1777_);
lean_inc(v___x_1797_);
v___x_1798_ = l_Lean_Syntax_node1(v_a_1772_, v___x_1797_, v___x_1777_);
v___x_1799_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__27));
v___x_1800_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1800_, 0, v_a_1772_);
lean_ctor_set(v___x_1800_, 1, v___x_1799_);
v___x_1801_ = l_Lean_Syntax_node5(v_a_1772_, v___x_1795_, v___x_1798_, v___x_1790_, v___x_1790_, v___x_1800_, v___x_1774_);
lean_inc_ref(v___y_1730_);
lean_inc(v_ref_1738_);
v___x_1802_ = lean_apply_3(v___f_1724_, v_ref_1738_, v___y_1730_, v_a_1773_);
if (lean_ptr_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; lean_object* v_a_1804_; lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1933_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
v_a_1804_ = lean_ctor_get(v___x_1802_, 1);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1806_ = v___x_1802_;
v_isShared_1807_ = v_isSharedCheck_1933_;
goto v_resetjp_1805_;
}
else
{
lean_inc(v_a_1804_);
lean_inc(v_a_1803_);
lean_dec(v___x_1802_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1933_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1931_; 
lean_inc_n(v_a_1772_, 2);
v___x_1808_ = l_Lean_Syntax_node1(v_a_1772_, v___x_1793_, v___x_1801_);
v___x_1809_ = l_Lean_Syntax_node4(v_a_1772_, v___x_1781_, v___x_1783_, v___x_1786_, v___x_1791_, v___x_1808_);
lean_inc_n(v___x_1779_, 4);
v___x_1810_ = l_Lean_Syntax_node2(v_a_1772_, v___x_1779_, v___x_1809_, v___x_1790_);
v___x_1811_ = lean_array_push(v_fst_1725_, v___x_1810_);
v___x_1812_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__28));
lean_inc_ref_n(v___x_1723_, 11);
lean_inc_ref_n(v___x_1722_, 11);
lean_inc_ref_n(v___x_1721_, 13);
v___x_1813_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1812_);
v___x_1814_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__29));
v___x_1815_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1814_);
v___x_1816_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30));
lean_inc_n(v_a_1803_, 54);
v___x_1817_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1817_, 0, v_a_1803_);
lean_ctor_set(v___x_1817_, 1, v___x_1816_);
v___x_1818_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1818_, 0, v_a_1803_);
lean_ctor_set(v___x_1818_, 1, v___x_1755_);
lean_ctor_set(v___x_1818_, 2, v___x_1789_);
v___x_1819_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__31));
v___x_1820_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1819_);
v___x_1821_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1821_, 0, v_a_1803_);
lean_ctor_set(v___x_1821_, 1, v___x_1746_);
v___x_1822_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__33);
v___x_1823_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__36));
lean_inc_n(v_currMacroScope_1737_, 5);
lean_inc_n(v_quotContext_1736_, 5);
v___x_1824_ = l_Lean_addMacroScope(v_quotContext_1736_, v___x_1823_, v_currMacroScope_1737_);
v___x_1825_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__38));
v___x_1826_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1826_, 0, v_a_1803_);
lean_ctor_set(v___x_1826_, 1, v___x_1822_);
lean_ctor_set(v___x_1826_, 2, v___x_1824_);
lean_ctor_set(v___x_1826_, 3, v___x_1825_);
v___x_1827_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1745_, v___x_1821_, v___x_1826_);
v___x_1828_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1828_, 0, v_a_1803_);
lean_ctor_set(v___x_1828_, 1, v___x_1758_);
v___x_1829_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1757_, v___x_1828_);
lean_inc(v___x_1777_);
lean_inc_n(v___x_1829_, 2);
v___x_1830_ = l_Lean_Syntax_node4(v_a_1803_, v___x_1755_, v___x_1829_, v___x_1829_, v___x_1829_, v___x_1777_);
lean_inc(v___x_1743_);
v___x_1831_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1743_, v___x_1827_, v___x_1830_);
lean_inc_ref_n(v___x_1818_, 9);
v___x_1832_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1820_, v___x_1818_, v___x_1831_);
v___x_1833_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1832_);
v___x_1834_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39));
v___x_1835_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1835_, 0, v_a_1803_);
lean_ctor_set(v___x_1835_, 1, v___x_1834_);
v___x_1836_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__40));
v___x_1837_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1836_);
v___x_1838_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__41));
v___x_1839_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1838_);
v___x_1840_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42));
v___x_1841_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1841_, 0, v_a_1803_);
lean_ctor_set(v___x_1841_, 1, v___x_1840_);
v___x_1842_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__44);
v___x_1843_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__45));
v___x_1844_ = l_Lean_addMacroScope(v_quotContext_1736_, v___x_1843_, v_currMacroScope_1737_);
v___x_1845_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__49));
v___x_1846_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1846_, 0, v_a_1803_);
lean_ctor_set(v___x_1846_, 1, v___x_1842_);
lean_ctor_set(v___x_1846_, 2, v___x_1844_);
lean_ctor_set(v___x_1846_, 3, v___x_1845_);
v___x_1847_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1846_);
v___x_1848_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1847_);
v___x_1849_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_1850_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1850_, 0, v_a_1803_);
lean_ctor_set(v___x_1850_, 1, v___x_1849_);
v___x_1851_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__51));
v___x_1852_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1851_);
v___x_1853_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__52));
v___x_1854_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1854_, 0, v_a_1803_);
lean_ctor_set(v___x_1854_, 1, v___x_1853_);
v___x_1855_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1852_, v___x_1854_);
v___x_1856_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1779_, v___x_1855_, v___x_1818_);
v___x_1857_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1856_);
lean_inc_n(v___x_1813_, 2);
v___x_1858_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1813_, v___x_1857_);
lean_inc_ref(v___x_1850_);
lean_inc_ref(v___x_1841_);
lean_inc(v___x_1839_);
v___x_1859_ = l_Lean_Syntax_node4(v_a_1803_, v___x_1839_, v___x_1841_, v___x_1848_, v___x_1850_, v___x_1858_);
v___x_1860_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__54);
v___x_1861_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__55));
v___x_1862_ = l_Lean_addMacroScope(v_quotContext_1736_, v___x_1861_, v_currMacroScope_1737_);
v___x_1863_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__58));
v___x_1864_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1864_, 0, v_a_1803_);
lean_ctor_set(v___x_1864_, 1, v___x_1860_);
lean_ctor_set(v___x_1864_, 2, v___x_1862_);
lean_ctor_set(v___x_1864_, 3, v___x_1863_);
v___x_1865_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__59));
v___x_1866_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1865_);
v___x_1867_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__60));
v___x_1868_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1867_);
v___x_1869_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__61));
v___x_1870_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1870_, 0, v_a_1803_);
lean_ctor_set(v___x_1870_, 1, v___x_1869_);
v___x_1871_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__63));
v___x_1872_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65);
v___x_1873_ = lean_box(0);
v___x_1874_ = l_Lean_addMacroScope(v_quotContext_1736_, v___x_1873_, v_currMacroScope_1737_);
v___x_1875_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66));
v___x_1876_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__67));
v___x_1877_ = l_Lean_Name_mkStr3(v___x_1721_, v___x_1875_, v___x_1876_);
v___x_1878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
v___x_1879_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__68));
v___x_1880_ = l_Lean_Name_mkStr2(v___x_1721_, v___x_1879_);
v___x_1881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1880_);
v___x_1882_ = l_Lean_Name_mkStr3(v___x_1721_, v___x_1722_, v___x_1723_);
v___x_1883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1882_);
v___x_1884_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1884_, 0, v___x_1883_);
lean_ctor_set(v___x_1884_, 1, v___x_1751_);
v___x_1885_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1885_, 0, v___x_1881_);
lean_ctor_set(v___x_1885_, 1, v___x_1884_);
v___x_1886_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1886_, 0, v___x_1878_);
lean_ctor_set(v___x_1886_, 1, v___x_1885_);
v___x_1887_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1887_, 0, v_a_1803_);
lean_ctor_set(v___x_1887_, 1, v___x_1872_);
lean_ctor_set(v___x_1887_, 2, v___x_1874_);
lean_ctor_set(v___x_1887_, 3, v___x_1886_);
v___x_1888_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1871_, v___x_1887_);
v___x_1889_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1868_, v___x_1870_, v___x_1888_);
v___x_1890_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1890_, 0, v_a_1803_);
lean_ctor_set(v___x_1890_, 1, v___x_1726_);
v___x_1891_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__70);
v___x_1892_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__71));
v___x_1893_ = l_Lean_addMacroScope(v_quotContext_1736_, v___x_1892_, v_currMacroScope_1737_);
v___x_1894_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1894_, 0, v_a_1803_);
lean_ctor_set(v___x_1894_, 1, v___x_1891_);
lean_ctor_set(v___x_1894_, 2, v___x_1893_);
lean_ctor_set(v___x_1894_, 3, v___x_1751_);
lean_inc_ref(v___x_1894_);
v___x_1895_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1894_);
v___x_1896_ = l_Lean_Syntax_node3(v_a_1803_, v___x_1755_, v___x_1732_, v___x_1890_, v___x_1895_);
v___x_1897_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__72));
v___x_1898_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1898_, 0, v_a_1803_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
v___x_1899_ = l_Lean_Syntax_node3(v_a_1803_, v___x_1866_, v___x_1889_, v___x_1896_, v___x_1898_);
v___x_1900_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1899_);
v___x_1901_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1743_, v___x_1864_, v___x_1900_);
v___x_1902_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1901_);
v___x_1903_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1902_);
v___x_1904_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__73));
v___x_1905_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1904_);
v___x_1906_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__74));
v___x_1907_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1906_);
v___x_1908_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1797_, v___x_1777_);
v___x_1909_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1909_, 0, v_a_1803_);
lean_ctor_set(v___x_1909_, 1, v___x_1799_);
v___x_1910_ = l_Lean_Syntax_node5(v_a_1803_, v___x_1907_, v___x_1908_, v___x_1818_, v___x_1818_, v___x_1909_, v___x_1894_);
v___x_1911_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1905_, v___x_1910_);
v___x_1912_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1779_, v___x_1911_, v___x_1818_);
v___x_1913_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__75));
v___x_1914_ = l_Lean_Name_mkStr4(v___x_1721_, v___x_1722_, v___x_1723_, v___x_1913_);
v___x_1915_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__76));
v___x_1916_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1916_, 0, v_a_1803_);
lean_ctor_set(v___x_1916_, 1, v___x_1915_);
v___x_1917_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1914_, v___x_1916_, v_snd_1727_);
v___x_1918_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1779_, v___x_1917_, v___x_1818_);
v___x_1919_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1755_, v___x_1912_, v___x_1918_);
v___x_1920_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1813_, v___x_1919_);
v___x_1921_ = l_Lean_Syntax_node4(v_a_1803_, v___x_1839_, v___x_1841_, v___x_1903_, v___x_1850_, v___x_1920_);
v___x_1922_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1755_, v___x_1859_, v___x_1921_);
v___x_1923_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1837_, v___x_1922_);
v___x_1924_ = l_Lean_Syntax_node7(v_a_1803_, v___x_1815_, v___x_1817_, v___x_1818_, v___x_1818_, v___x_1818_, v___x_1833_, v___x_1835_, v___x_1923_);
v___x_1925_ = l_Lean_Syntax_node2(v_a_1803_, v___x_1779_, v___x_1924_, v___x_1818_);
v___x_1926_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1755_, v___x_1925_);
v___x_1927_ = l_Lean_Syntax_node1(v_a_1803_, v___x_1813_, v___x_1926_);
v___x_1928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1928_, 0, v___x_1811_);
lean_ctor_set(v___x_1928_, 1, v___x_1927_);
v___x_1929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1928_);
if (v_isShared_1807_ == 0)
{
lean_ctor_set(v___x_1806_, 0, v___x_1929_);
v___x_1931_ = v___x_1806_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1932_, 1, v_a_1804_);
v___x_1931_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
return v___x_1931_;
}
}
}
else
{
lean_object* v_a_1934_; lean_object* v_a_1935_; lean_object* v___x_1937_; uint8_t v_isShared_1938_; uint8_t v_isSharedCheck_1942_; 
lean_dec(v___x_1801_);
lean_dec(v___x_1797_);
lean_dec(v___x_1793_);
lean_dec(v___x_1791_);
lean_dec_ref_known(v___x_1790_, 3);
lean_dec(v___x_1786_);
lean_dec_ref_known(v___x_1783_, 2);
lean_dec(v___x_1781_);
lean_dec(v___x_1779_);
lean_dec(v___x_1777_);
lean_dec(v_a_1772_);
lean_dec(v___x_1757_);
lean_dec(v___x_1745_);
lean_dec(v___x_1743_);
lean_dec(v___x_1732_);
lean_dec(v_snd_1727_);
lean_dec_ref(v___x_1726_);
lean_dec(v_fst_1725_);
lean_dec_ref(v___x_1723_);
lean_dec_ref(v___x_1722_);
lean_dec_ref(v___x_1721_);
v_a_1934_ = lean_ctor_get(v___x_1802_, 0);
v_a_1935_ = lean_ctor_get(v___x_1802_, 1);
v_isSharedCheck_1942_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1942_ == 0)
{
v___x_1937_ = v___x_1802_;
v_isShared_1938_ = v_isSharedCheck_1942_;
goto v_resetjp_1936_;
}
else
{
lean_inc(v_a_1935_);
lean_inc(v_a_1934_);
lean_dec(v___x_1802_);
v___x_1937_ = lean_box(0);
v_isShared_1938_ = v_isSharedCheck_1942_;
goto v_resetjp_1936_;
}
v_resetjp_1936_:
{
lean_object* v___x_1940_; 
if (v_isShared_1938_ == 0)
{
v___x_1940_ = v___x_1937_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v_a_1934_);
lean_ctor_set(v_reuseFailAlloc_1941_, 1, v_a_1935_);
v___x_1940_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
return v___x_1940_;
}
}
}
}
else
{
lean_object* v_a_1943_; lean_object* v_a_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1951_; 
lean_dec(v_macroScope_1762_);
lean_dec(v___x_1761_);
lean_dec(v___x_1757_);
lean_dec(v___x_1754_);
lean_dec(v___x_1745_);
lean_dec(v___x_1743_);
lean_dec(v___x_1741_);
lean_dec(v___x_1733_);
lean_dec(v___x_1732_);
lean_dec(v_snd_1727_);
lean_dec_ref(v___x_1726_);
lean_dec(v_fst_1725_);
lean_dec_ref(v___f_1724_);
lean_dec_ref(v___x_1723_);
lean_dec_ref(v___x_1722_);
lean_dec_ref(v___x_1721_);
v_a_1943_ = lean_ctor_get(v___x_1771_, 0);
v_a_1944_ = lean_ctor_get(v___x_1771_, 1);
v_isSharedCheck_1951_ = !lean_is_exclusive(v___x_1771_);
if (v_isSharedCheck_1951_ == 0)
{
v___x_1946_ = v___x_1771_;
v_isShared_1947_ = v_isSharedCheck_1951_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_a_1944_);
lean_inc(v_a_1943_);
lean_dec(v___x_1771_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1951_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v___x_1949_; 
if (v_isShared_1947_ == 0)
{
v___x_1949_ = v___x_1946_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_a_1943_);
lean_ctor_set(v_reuseFailAlloc_1950_, 1, v_a_1944_);
v___x_1949_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
return v___x_1949_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__1___boxed(lean_object* v___x_1967_, lean_object* v___x_1968_, lean_object* v___x_1969_, lean_object* v___x_1970_, lean_object* v___x_1971_, lean_object* v___x_1972_, lean_object* v___f_1973_, lean_object* v_fst_1974_, lean_object* v___x_1975_, lean_object* v_snd_1976_, lean_object* v_x_1977_, lean_object* v_h_x3f_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_){
_start:
{
lean_object* v_res_1981_; 
v_res_1981_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__1(v___x_1967_, v___x_1968_, v___x_1969_, v___x_1970_, v___x_1971_, v___x_1972_, v___f_1973_, v_fst_1974_, v___x_1975_, v_snd_1976_, v_x_1977_, v_h_x3f_1978_, v___y_1979_, v___y_1980_);
lean_dec_ref(v___y_1979_);
lean_dec(v_h_x3f_1978_);
lean_dec(v___x_1969_);
lean_dec(v___x_1968_);
lean_dec(v___x_1967_);
return v_res_1981_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg(lean_object* v_a_1983_, lean_object* v_b_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_){
_start:
{
lean_object* v_array_1987_; lean_object* v_start_1988_; lean_object* v_stop_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_2082_; 
v_array_1987_ = lean_ctor_get(v_a_1983_, 0);
v_start_1988_ = lean_ctor_get(v_a_1983_, 1);
v_stop_1989_ = lean_ctor_get(v_a_1983_, 2);
v_isSharedCheck_2082_ = !lean_is_exclusive(v_a_1983_);
if (v_isSharedCheck_2082_ == 0)
{
v___x_1991_ = v_a_1983_;
v_isShared_1992_ = v_isSharedCheck_2082_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_stop_1989_);
lean_inc(v_start_1988_);
lean_inc(v_array_1987_);
lean_dec(v_a_1983_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_2082_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
uint8_t v___x_1993_; 
v___x_1993_ = lean_nat_dec_lt(v_start_1988_, v_stop_1989_);
if (v___x_1993_ == 0)
{
lean_object* v___x_1994_; 
lean_del_object(v___x_1991_);
lean_dec(v_stop_1989_);
lean_dec(v_start_1988_);
lean_dec_ref(v_array_1987_);
v___x_1994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1994_, 0, v_b_1984_);
lean_ctor_set(v___x_1994_, 1, v___y_1986_);
return v___x_1994_;
}
else
{
lean_object* v_fst_1995_; lean_object* v_snd_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2081_; 
v_fst_1995_ = lean_ctor_get(v_b_1984_, 0);
v_snd_1996_ = lean_ctor_get(v_b_1984_, 1);
v_isSharedCheck_2081_ = !lean_is_exclusive(v_b_1984_);
if (v_isSharedCheck_2081_ == 0)
{
v___x_1998_ = v_b_1984_;
v_isShared_1999_ = v_isSharedCheck_2081_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_snd_1996_);
lean_inc(v_fst_1995_);
lean_dec(v_b_1984_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2081_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_2000_ = lean_unsigned_to_nat(1u);
v___x_2001_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0));
v___x_2002_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1));
v___x_2003_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2));
v___x_2004_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4));
v___x_2005_ = lean_nat_add(v_start_1988_, v___x_2000_);
lean_inc_ref(v_array_1987_);
if (v_isShared_1992_ == 0)
{
lean_ctor_set(v___x_1991_, 1, v___x_2005_);
v___x_2007_ = v___x_1991_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v_array_1987_);
lean_ctor_set(v_reuseFailAlloc_2080_, 1, v___x_2005_);
lean_ctor_set(v_reuseFailAlloc_2080_, 2, v_stop_1989_);
v___x_2007_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
lean_object* v___y_2009_; lean_object* v___x_2033_; uint8_t v___x_2034_; 
v___x_2033_ = lean_array_fget(v_array_1987_, v_start_1988_);
lean_dec(v_start_1988_);
lean_dec_ref(v_array_1987_);
lean_inc(v___x_2033_);
v___x_2034_ = l_Lean_Syntax_isOfKind(v___x_2033_, v___x_2004_);
if (v___x_2034_ == 0)
{
lean_object* v___x_2035_; 
lean_dec(v___x_2033_);
v___x_2035_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1986_);
if (lean_ptr_tag(v___x_2035_) == 0)
{
lean_object* v_a_2036_; lean_object* v___x_2038_; 
v_a_2036_ = lean_ctor_get(v___x_2035_, 1);
lean_inc(v_a_2036_);
lean_dec_ref_known(v___x_2035_, 2);
if (v_isShared_1999_ == 0)
{
v___x_2038_ = v___x_1998_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_fst_1995_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v_snd_1996_);
v___x_2038_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
v_a_1983_ = v___x_2007_;
v_b_1984_ = v___x_2038_;
v___y_1986_ = v_a_2036_;
goto _start;
}
}
else
{
lean_object* v_a_2041_; lean_object* v_a_2042_; lean_object* v___x_2044_; uint8_t v_isShared_2045_; uint8_t v_isSharedCheck_2049_; 
lean_dec_ref(v___x_2007_);
lean_del_object(v___x_1998_);
lean_dec(v_snd_1996_);
lean_dec(v_fst_1995_);
v_a_2041_ = lean_ctor_get(v___x_2035_, 0);
v_a_2042_ = lean_ctor_get(v___x_2035_, 1);
v_isSharedCheck_2049_ = !lean_is_exclusive(v___x_2035_);
if (v_isSharedCheck_2049_ == 0)
{
v___x_2044_ = v___x_2035_;
v_isShared_2045_ = v_isSharedCheck_2049_;
goto v_resetjp_2043_;
}
else
{
lean_inc(v_a_2042_);
lean_inc(v_a_2041_);
lean_dec(v___x_2035_);
v___x_2044_ = lean_box(0);
v_isShared_2045_ = v_isSharedCheck_2049_;
goto v_resetjp_2043_;
}
v_resetjp_2043_:
{
lean_object* v___x_2047_; 
if (v_isShared_2045_ == 0)
{
v___x_2047_ = v___x_2044_;
goto v_reusejp_2046_;
}
else
{
lean_object* v_reuseFailAlloc_2048_; 
v_reuseFailAlloc_2048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2048_, 0, v_a_2041_);
lean_ctor_set(v_reuseFailAlloc_2048_, 1, v_a_2042_);
v___x_2047_ = v_reuseFailAlloc_2048_;
goto v_reusejp_2046_;
}
v_reusejp_2046_:
{
return v___x_2047_;
}
}
}
}
else
{
lean_object* v___f_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; uint8_t v___x_2055_; 
v___f_2050_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___closed__0));
v___x_2051_ = lean_unsigned_to_nat(3u);
v___x_2052_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__5));
v___x_2053_ = lean_unsigned_to_nat(0u);
v___x_2054_ = l_Lean_Syntax_getArg(v___x_2033_, v___x_2053_);
v___x_2055_ = l_Lean_Syntax_isNone(v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; uint8_t v___x_2057_; 
v___x_2056_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_2054_);
v___x_2057_ = l_Lean_Syntax_matchesNull(v___x_2054_, v___x_2056_);
if (v___x_2057_ == 0)
{
lean_object* v___x_2058_; 
lean_dec(v___x_2054_);
lean_dec(v___x_2033_);
v___x_2058_ = l_Lean_Macro_throwUnsupported___redArg(v___y_1986_);
if (lean_ptr_tag(v___x_2058_) == 0)
{
lean_object* v_a_2059_; lean_object* v___x_2061_; 
v_a_2059_ = lean_ctor_get(v___x_2058_, 1);
lean_inc(v_a_2059_);
lean_dec_ref_known(v___x_2058_, 2);
if (v_isShared_1999_ == 0)
{
v___x_2061_ = v___x_1998_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v_fst_1995_);
lean_ctor_set(v_reuseFailAlloc_2063_, 1, v_snd_1996_);
v___x_2061_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
v_a_1983_ = v___x_2007_;
v_b_1984_ = v___x_2061_;
v___y_1986_ = v_a_2059_;
goto _start;
}
}
else
{
lean_object* v_a_2064_; lean_object* v_a_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2072_; 
lean_dec_ref(v___x_2007_);
lean_del_object(v___x_1998_);
lean_dec(v_snd_1996_);
lean_dec(v_fst_1995_);
v_a_2064_ = lean_ctor_get(v___x_2058_, 0);
v_a_2065_ = lean_ctor_get(v___x_2058_, 1);
v_isSharedCheck_2072_ = !lean_is_exclusive(v___x_2058_);
if (v_isSharedCheck_2072_ == 0)
{
v___x_2067_ = v___x_2058_;
v_isShared_2068_ = v_isSharedCheck_2072_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_a_2065_);
lean_inc(v_a_2064_);
lean_dec(v___x_2058_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2072_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v___x_2070_; 
if (v_isShared_2068_ == 0)
{
v___x_2070_ = v___x_2067_;
goto v_reusejp_2069_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v_a_2064_);
lean_ctor_set(v_reuseFailAlloc_2071_, 1, v_a_2065_);
v___x_2070_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2069_;
}
v_reusejp_2069_:
{
return v___x_2070_;
}
}
}
}
else
{
lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; 
lean_del_object(v___x_1998_);
v___x_2073_ = l_Lean_Syntax_getArg(v___x_2054_, v___x_2053_);
lean_dec(v___x_2054_);
v___x_2074_ = lean_box(0);
v___x_2075_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2073_);
v___x_2076_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__1(v___x_2033_, v___x_2000_, v___x_2051_, v___x_2001_, v___x_2002_, v___x_2003_, v___f_2050_, v_fst_1995_, v___x_2052_, v_snd_1996_, v___x_2074_, v___x_2075_, v___y_1985_, v___y_1986_);
lean_dec_ref_known(v___x_2075_, 1);
lean_dec(v___x_2033_);
v___y_2009_ = v___x_2076_;
goto v___jp_2008_;
}
}
else
{
lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; 
lean_dec(v___x_2054_);
lean_del_object(v___x_1998_);
v___x_2077_ = lean_box(0);
v___x_2078_ = lean_box(0);
v___x_2079_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___lam__1(v___x_2033_, v___x_2000_, v___x_2051_, v___x_2001_, v___x_2002_, v___x_2003_, v___f_2050_, v_fst_1995_, v___x_2052_, v_snd_1996_, v___x_2077_, v___x_2078_, v___y_1985_, v___y_1986_);
lean_dec(v___x_2033_);
v___y_2009_ = v___x_2079_;
goto v___jp_2008_;
}
}
v___jp_2008_:
{
if (lean_ptr_tag(v___y_2009_) == 0)
{
lean_object* v_a_2010_; 
v_a_2010_ = lean_ctor_get(v___y_2009_, 0);
lean_inc(v_a_2010_);
if (lean_obj_tag(v_a_2010_) == 0)
{
lean_object* v_a_2011_; lean_object* v___x_2013_; uint8_t v_isShared_2014_; uint8_t v_isSharedCheck_2019_; 
lean_dec_ref(v___x_2007_);
v_a_2011_ = lean_ctor_get(v___y_2009_, 1);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___y_2009_);
if (v_isSharedCheck_2019_ == 0)
{
lean_object* v_unused_2020_; 
v_unused_2020_ = lean_ctor_get(v___y_2009_, 0);
lean_dec(v_unused_2020_);
v___x_2013_ = v___y_2009_;
v_isShared_2014_ = v_isSharedCheck_2019_;
goto v_resetjp_2012_;
}
else
{
lean_inc(v_a_2011_);
lean_dec(v___y_2009_);
v___x_2013_ = lean_box(0);
v_isShared_2014_ = v_isSharedCheck_2019_;
goto v_resetjp_2012_;
}
v_resetjp_2012_:
{
lean_object* v_a_2015_; lean_object* v___x_2017_; 
v_a_2015_ = lean_ctor_get(v_a_2010_, 0);
lean_inc(v_a_2015_);
lean_dec_ref_known(v_a_2010_, 1);
if (v_isShared_2014_ == 0)
{
lean_ctor_set(v___x_2013_, 0, v_a_2015_);
v___x_2017_ = v___x_2013_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_a_2015_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v_a_2011_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
else
{
lean_object* v_a_2021_; lean_object* v_a_2022_; 
v_a_2021_ = lean_ctor_get(v___y_2009_, 1);
lean_inc(v_a_2021_);
lean_dec_ref_known(v___y_2009_, 2);
v_a_2022_ = lean_ctor_get(v_a_2010_, 0);
lean_inc(v_a_2022_);
lean_dec_ref_known(v_a_2010_, 1);
v_a_1983_ = v___x_2007_;
v_b_1984_ = v_a_2022_;
v___y_1986_ = v_a_2021_;
goto _start;
}
}
else
{
lean_object* v_a_2024_; lean_object* v_a_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2032_; 
lean_dec_ref(v___x_2007_);
v_a_2024_ = lean_ctor_get(v___y_2009_, 0);
v_a_2025_ = lean_ctor_get(v___y_2009_, 1);
v_isSharedCheck_2032_ = !lean_is_exclusive(v___y_2009_);
if (v_isSharedCheck_2032_ == 0)
{
v___x_2027_ = v___y_2009_;
v_isShared_2028_ = v_isSharedCheck_2032_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_a_2025_);
lean_inc(v_a_2024_);
lean_dec(v___y_2009_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2032_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v___x_2030_; 
if (v_isShared_2028_ == 0)
{
v___x_2030_ = v___x_2027_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_a_2024_);
lean_ctor_set(v_reuseFailAlloc_2031_, 1, v_a_2025_);
v___x_2030_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
return v___x_2030_;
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg___boxed(lean_object* v_a_2083_, lean_object* v_b_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v_res_2087_; 
v_res_2087_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg(v_a_2083_, v_b_2084_, v___y_2085_, v___y_2086_);
lean_dec_ref(v___y_2085_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2(lean_object* v_inst_2088_, lean_object* v_R_2089_, lean_object* v_a_2090_, lean_object* v_b_2091_, lean_object* v_c_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_){
_start:
{
lean_object* v___x_2095_; 
v___x_2095_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___redArg(v_a_2090_, v_b_2091_, v___y_2093_, v___y_2094_);
return v___x_2095_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2___boxed(lean_object* v_inst_2096_, lean_object* v_R_2097_, lean_object* v_a_2098_, lean_object* v_b_2099_, lean_object* v_c_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__2(v_inst_2096_, v_R_2097_, v_a_2098_, v_b_2099_, v_c_2100_, v___y_2101_, v___y_2102_);
lean_dec_ref(v___y_2101_);
return v_res_2103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1(){
_start:
{
lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; 
v___x_2111_ = l_Lean_Elab_macroAttribute;
v___x_2112_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__1));
v___x_2113_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___closed__1));
v___x_2114_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_expandDoFor___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2111_, v___x_2112_, v___x_2113_, v___x_2114_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___boxed(lean_object* v_a_2117_){
_start:
{
lean_object* v_res_2118_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1();
v_res_2118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2118_, 0, _res.v0);
}
return v_res_2118_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__2(void){
_start:
{
lean_object* v___x_2125_; lean_object* v___x_2126_; 
v___x_2125_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__1));
v___x_2126_ = l_Lean_stringToMessageData(v___x_2125_);
return v___x_2126_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__3(void){
_start:
{
lean_object* v___x_2127_; lean_object* v___x_2128_; 
v___x_2127_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__2, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__2_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__2);
v___x_2128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2128_, 0, v___x_2127_);
return v___x_2128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg(lean_object* v_invClause_2140_, lean_object* v_h_x3f_2141_, lean_object* v_xs_2142_, lean_object* v_00_u03b1_2143_, lean_object* v_mi_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_){
_start:
{
uint8_t v___y_2153_; lean_object* v___y_2154_; 
if (!lean_is_scalar(v_h_x3f_2141_))
{
uint8_t v___x_2201_; lean_object* v___x_2202_; 
v___x_2201_ = 1;
v___x_2202_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__8));
v___y_2153_ = v___x_2201_;
v___y_2154_ = v___x_2202_;
goto v___jp_2152_;
}
else
{
uint8_t v___x_2199_; lean_object* v___x_2200_; 
v___x_2199_ = 1;
v___x_2200_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__6));
v___y_2153_ = v___x_2199_;
v___y_2154_ = v___x_2200_;
goto v___jp_2152_;
}
v___jp_2152_:
{
lean_object* v_toCold_2155_; lean_object* v_currRecDepth_2156_; lean_object* v_ref_2157_; uint16_t v_optionFlags_2158_; uint8_t v_suppressElabErrors_2159_; uint8_t v_checkDeprecated_2160_; uint8_t v_isRecordingDeps_2161_; lean_object* v_ref_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v_env_2165_; uint8_t v___x_2166_; 
v_toCold_2155_ = lean_ctor_get(v_a_2149_, 0);
v_currRecDepth_2156_ = lean_ctor_get(v_a_2149_, 1);
v_ref_2157_ = lean_ctor_get(v_a_2149_, 2);
v_optionFlags_2158_ = lean_ctor_get_uint16(v_a_2149_, sizeof(void*)*3);
v_suppressElabErrors_2159_ = lean_ctor_get_uint8(v_a_2149_, sizeof(void*)*3 + 2);
v_checkDeprecated_2160_ = lean_ctor_get_uint8(v_a_2149_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2161_ = lean_ctor_get_uint8(v_a_2149_, sizeof(void*)*3 + 4);
v_ref_2162_ = l_Lean_replaceRef(v_invClause_2140_, v_ref_2157_);
lean_inc(v_ref_2162_);
lean_inc(v_currRecDepth_2156_);
lean_inc_ref(v_toCold_2155_);
v___x_2163_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2163_, 0, v_toCold_2155_);
lean_ctor_set(v___x_2163_, 1, v_currRecDepth_2156_);
lean_ctor_set(v___x_2163_, 2, v_ref_2162_);
lean_ctor_set_uint16(v___x_2163_, sizeof(void*)*3, v_optionFlags_2158_);
lean_ctor_set_uint8(v___x_2163_, sizeof(void*)*3 + 2, v_suppressElabErrors_2159_);
lean_ctor_set_uint8(v___x_2163_, sizeof(void*)*3 + 3, v_checkDeprecated_2160_);
lean_ctor_set_uint8(v___x_2163_, sizeof(void*)*3 + 4, v_isRecordingDeps_2161_);
v___x_2164_ = lean_st_ref_get(v_a_2150_);
v_env_2165_ = lean_ctor_get(v___x_2164_, 0);
lean_inc_ref(v_env_2165_);
lean_dec(v___x_2164_);
v___x_2166_ = l_Lean_Environment_contains(v_env_2165_, v___y_2154_, v___y_2153_);
lean_dec_ref(v_env_2165_);
if (v___x_2166_ == 0)
{
lean_object* v___x_2167_; uint8_t v_tag_2168_; 
lean_dec_ref_known(v___x_2163_, 3);
lean_dec(v_ref_2162_);
lean_dec_ref(v_mi_2144_);
lean_dec_ref(v_00_u03b1_2143_);
lean_dec_ref(v_xs_2142_);
v___x_2167_ = lean_box(0);
v_tag_2168_ = 0;
struct lean_results_1 _res = {v___x_2167_, v_tag_2168_};
return _res;
}
else
{
lean_object* v_m_2169_; lean_object* v___y_2170_; uint8_t v___y_2171_; 
v_m_2169_ = lean_ctor_get(v_mi_2144_, 0);
lean_inc_ref(v_m_2169_);
lean_dec_ref(v_mi_2144_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_m_2169_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v___x_2163_, v_a_2150_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (v___y_2171_ == 0)
{
lean_object* v___x_2172_; 
v___x_2172_ = lean_infer_type(v_xs_2142_, v_a_2147_, v_a_2148_, v___x_2163_, v_a_2150_);
if (lean_ptr_tag(v___x_2172_) == 0)
{
lean_object* v_a_2173_; lean_object* v___y_2174_; uint8_t v___y_2175_; 
v_a_2173_ = lean_ctor_get(v___x_2172_, 0);
lean_inc(v_a_2173_);
lean_dec_ref_known(v___x_2172_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_a_2173_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v___x_2163_, v_a_2150_);
v___y_2174_ = _res.v0;
v___y_2175_ = _res.v1;
}
if (v___y_2175_ == 0)
{
lean_object* v___y_2176_; uint8_t v___y_2177_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_00_u03b1_2143_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v___x_2163_, v_a_2150_);
v___y_2176_ = _res.v0;
v___y_2177_ = _res.v1;
}
if (v___y_2177_ == 0)
{
uint8_t v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___y_2185_; uint8_t v___y_2186_; 
v___x_2178_ = 0;
v___x_2179_ = l_Lean_SourceInfo_fromRef(v_ref_2162_, v___x_2178_);
lean_dec(v_ref_2162_);
v___x_2180_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0));
lean_inc(v___y_2154_);
v___x_2181_ = l_Lean_mkIdent(v___y_2154_);
v___x_2182_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
lean_inc(v___x_2179_);
v___x_2183_ = l_Lean_Syntax_node3(v___x_2179_, v___x_2182_, v___y_2170_, v___y_2174_, v___y_2176_);
v___x_2184_ = l_Lean_Syntax_node2(v___x_2179_, v___x_2180_, v___x_2181_, v___x_2183_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabType(v___x_2184_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v___x_2163_, v_a_2150_);
v___y_2185_ = _res.v0;
v___y_2186_ = _res.v1;
}
if (v___y_2186_ == 0)
{
lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___y_2189_; uint8_t v___y_2190_; 
v___x_2187_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__3, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__3_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__3);
v___x_2188_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkInstMVar(v___y_2185_, v___x_2187_, v_a_2145_, v_a_2146_, v_a_2147_, v_a_2148_, v___x_2163_, v_a_2150_);
v___y_2189_ = _res.v0;
v___y_2190_ = _res.v1;
}
lean_dec_ref_known(v___x_2163_, 3);
if (v___y_2190_ == 0)
{
uint8_t v_tag_2191_; 
lean_dec(v___y_2189_);
v_tag_2191_ = 0;
struct lean_results_1 _res = {v___x_2188_, v_tag_2191_};
return _res;
}
else
{
uint8_t v_tag_2192_; 
v_tag_2192_ = 1;
struct lean_results_1 _res = {v___y_2189_, v_tag_2192_};
return _res;
}
}
else
{
uint8_t v_tag_2193_; 
lean_dec_ref_known(v___x_2163_, 3);
v_tag_2193_ = 1;
struct lean_results_1 _res = {v___y_2185_, v_tag_2193_};
return _res;
}
}
else
{
uint8_t v_tag_2194_; 
lean_dec(v___y_2174_);
lean_dec(v___y_2170_);
lean_dec_ref_known(v___x_2163_, 3);
lean_dec(v_ref_2162_);
v_tag_2194_ = 1;
struct lean_results_1 _res = {v___y_2176_, v_tag_2194_};
return _res;
}
}
else
{
uint8_t v_tag_2195_; 
lean_dec(v___y_2170_);
lean_dec_ref_known(v___x_2163_, 3);
lean_dec(v_ref_2162_);
lean_dec_ref(v_00_u03b1_2143_);
v_tag_2195_ = 1;
struct lean_results_1 _res = {v___y_2174_, v_tag_2195_};
return _res;
}
}
else
{
lean_object* v_a_2196_; uint8_t v_tag_2197_; 
lean_dec(v___y_2170_);
lean_dec_ref_known(v___x_2163_, 3);
lean_dec(v_ref_2162_);
lean_dec_ref(v_00_u03b1_2143_);
v_a_2196_ = lean_ctor_get(v___x_2172_, 0);
lean_inc(v_a_2196_);
lean_dec_ref_known(v___x_2172_, 1);
v_tag_2197_ = 1;
struct lean_results_1 _res = {v_a_2196_, v_tag_2197_};
return _res;
}
}
else
{
uint8_t v_tag_2198_; 
lean_dec_ref_known(v___x_2163_, 3);
lean_dec(v_ref_2162_);
lean_dec_ref(v_00_u03b1_2143_);
lean_dec_ref(v_xs_2142_);
v_tag_2198_ = 1;
struct lean_results_1 _res = {v___y_2170_, v_tag_2198_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___boxed(lean_object* v_invClause_2203_, lean_object* v_h_x3f_2204_, lean_object* v_xs_2205_, lean_object* v_00_u03b1_2206_, lean_object* v_mi_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_){
_start:
{
lean_object* v_res_2215_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg(v_invClause_2203_, v_h_x3f_2204_, v_xs_2205_, v_00_u03b1_2206_, v_mi_2207_, v_a_2208_, v_a_2209_, v_a_2210_, v_a_2211_, v_a_2212_, v_a_2213_);
v_res_2215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2215_, 0, _res.v0);
}
lean_dec(v_a_2213_);
lean_dec_ref(v_a_2212_);
lean_dec(v_a_2211_);
lean_dec_ref(v_a_2210_);
lean_dec(v_a_2209_);
lean_dec_ref(v_a_2208_);
lean_dec(v_h_x3f_2204_);
lean_dec(v_invClause_2203_);
return v_res_2215_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn(lean_object* v_invClause_2216_, lean_object* v_h_x3f_2217_, lean_object* v_xs_2218_, lean_object* v_00_u03b1_2219_, lean_object* v_mi_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_){
_start:
{
return l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg(v_invClause_2216_, v_h_x3f_2217_, v_xs_2218_, v_00_u03b1_2219_, v_mi_2220_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___boxed(lean_object* v_invClause_2231_, lean_object* v_h_x3f_2232_, lean_object* v_xs_2233_, lean_object* v_00_u03b1_2234_, lean_object* v_mi_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_){
_start:
{
lean_object* v_res_2244_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn(v_invClause_2231_, v_h_x3f_2232_, v_xs_2233_, v_00_u03b1_2234_, v_mi_2235_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_, v_a_2240_, v_a_2241_, v_a_2242_);
v_res_2244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2244_, 0, _res.v0);
}
lean_dec(v_a_2242_);
lean_dec_ref(v_a_2241_);
lean_dec(v_a_2240_);
lean_dec_ref(v_a_2239_);
lean_dec(v_a_2238_);
lean_dec_ref(v_a_2237_);
lean_dec_ref(v_a_2236_);
lean_dec(v_h_x3f_2232_);
lean_dec(v_invClause_2231_);
return v_res_2244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___redArg(lean_object* v_e_2245_, lean_object* v___y_2246_){
_start:
{
uint8_t v___x_2248_; 
v___x_2248_ = l_Lean_Expr_hasMVar(v_e_2245_);
if (v___x_2248_ == 0)
{
uint8_t v_tag_2249_; 
v_tag_2249_ = 0;
struct lean_results_1 _res = {v_e_2245_, v_tag_2249_};
return _res;
}
else
{
lean_object* v___x_2250_; lean_object* v_mctx_2251_; lean_object* v___x_2252_; lean_object* v_fst_2253_; lean_object* v_snd_2254_; lean_object* v___x_2255_; lean_object* v_cache_2256_; lean_object* v_zetaDeltaFVarIds_2257_; lean_object* v_postponed_2258_; lean_object* v_diag_2259_; lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2268_; 
v___x_2250_ = lean_st_ref_get(v___y_2246_);
v_mctx_2251_ = lean_ctor_get(v___x_2250_, 0);
lean_inc_ref(v_mctx_2251_);
lean_dec(v___x_2250_);
v___x_2252_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2245_, v_mctx_2251_);
v_fst_2253_ = lean_ctor_get(v___x_2252_, 0);
lean_inc(v_fst_2253_);
v_snd_2254_ = lean_ctor_get(v___x_2252_, 1);
lean_inc(v_snd_2254_);
lean_dec_ref(v___x_2252_);
v___x_2255_ = lean_st_ref_take(v___y_2246_);
v_cache_2256_ = lean_ctor_get(v___x_2255_, 1);
v_zetaDeltaFVarIds_2257_ = lean_ctor_get(v___x_2255_, 2);
v_postponed_2258_ = lean_ctor_get(v___x_2255_, 3);
v_diag_2259_ = lean_ctor_get(v___x_2255_, 4);
v_isSharedCheck_2268_ = !lean_is_exclusive(v___x_2255_);
if (v_isSharedCheck_2268_ == 0)
{
lean_object* v_unused_2269_; 
v_unused_2269_ = lean_ctor_get(v___x_2255_, 0);
lean_dec(v_unused_2269_);
v___x_2261_ = v___x_2255_;
v_isShared_2262_ = v_isSharedCheck_2268_;
goto v_resetjp_2260_;
}
else
{
lean_inc(v_diag_2259_);
lean_inc(v_postponed_2258_);
lean_inc(v_zetaDeltaFVarIds_2257_);
lean_inc(v_cache_2256_);
lean_dec(v___x_2255_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2268_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
lean_object* v___x_2264_; 
if (v_isShared_2262_ == 0)
{
lean_ctor_set(v___x_2261_, 0, v_snd_2254_);
v___x_2264_ = v___x_2261_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v_snd_2254_);
lean_ctor_set(v_reuseFailAlloc_2267_, 1, v_cache_2256_);
lean_ctor_set(v_reuseFailAlloc_2267_, 2, v_zetaDeltaFVarIds_2257_);
lean_ctor_set(v_reuseFailAlloc_2267_, 3, v_postponed_2258_);
lean_ctor_set(v_reuseFailAlloc_2267_, 4, v_diag_2259_);
v___x_2264_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
lean_object* v___x_2265_; uint8_t v_tag_2266_; 
v___x_2265_ = lean_st_ref_put(v___y_2246_, v___x_2264_);
v_tag_2266_ = 0;
struct lean_results_1 _res = {v_fst_2253_, v_tag_2266_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___redArg___boxed(lean_object* v_e_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_){
_start:
{
lean_object* v_res_2273_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___redArg(v_e_2270_, v___y_2271_);
v_res_2273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2273_, 0, _res.v0);
}
lean_dec(v___y_2271_);
return v_res_2273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0(lean_object* v_e_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___redArg(v_e_2274_, v___y_2279_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___boxed(lean_object* v_e_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v_res_2294_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0(v_e_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_, v___y_2292_);
v_res_2294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2294_, 0, _res.v0);
}
lean_dec(v___y_2292_);
lean_dec_ref(v___y_2291_);
lean_dec(v___y_2290_);
lean_dec_ref(v___y_2289_);
lean_dec(v___y_2288_);
lean_dec_ref(v___y_2287_);
lean_dec_ref(v___y_2286_);
return v_res_2294_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f(lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_){
_start:
{
lean_object* v___x_2309_; lean_object* v_env_2310_; lean_object* v___x_2311_; uint8_t v___x_2312_; uint8_t v___x_2313_; 
v___x_2309_ = lean_st_ref_get(v_a_2307_);
v_env_2310_ = lean_ctor_get(v___x_2309_, 0);
lean_inc_ref(v_env_2310_);
lean_dec(v___x_2309_);
v___x_2311_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___closed__2));
v___x_2312_ = 1;
v___x_2313_ = l_Lean_Environment_contains(v_env_2310_, v___x_2311_, v___x_2312_);
lean_dec_ref(v_env_2310_);
if (v___x_2313_ == 0)
{
lean_object* v___x_2314_; uint8_t v_tag_2315_; 
v___x_2314_ = lean_box(0);
v_tag_2315_ = 0;
struct lean_results_1 _res = {v___x_2314_, v_tag_2315_};
return _res;
}
else
{
lean_object* v___y_2316_; uint8_t v___y_2317_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v___x_2311_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
v___y_2316_ = _res.v0;
v___y_2317_ = _res.v1;
}
if (v___y_2317_ == 0)
{
lean_object* v___x_2318_; 
lean_inc(v___y_2316_);
v___x_2318_ = lean_infer_type(v___y_2316_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
if (lean_ptr_tag(v___x_2318_) == 0)
{
lean_object* v_a_2319_; uint8_t v___x_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; 
v_a_2319_ = lean_ctor_get(v___x_2318_, 0);
lean_inc(v_a_2319_);
lean_dec_ref_known(v___x_2318_, 1);
v___x_2320_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_2319_, v___x_2320_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
lean_object* v_fst_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; uint8_t v___x_2326_; 
v_fst_2323_ = lean_ctor_get(v___y_2321_, 0);
lean_inc(v_fst_2323_);
lean_dec(v___y_2321_);
v___x_2324_ = lean_unsigned_to_nat(0u);
v___x_2325_ = lean_array_get_size(v_fst_2323_);
v___x_2326_ = lean_nat_dec_lt(v___x_2324_, v___x_2325_);
if (v___x_2326_ == 0)
{
lean_object* v___x_2327_; uint8_t v_tag_2328_; 
lean_dec(v_fst_2323_);
lean_dec(v___y_2316_);
v___x_2327_ = lean_box(0);
v_tag_2328_ = 0;
struct lean_results_1 _res = {v___x_2327_, v_tag_2328_};
return _res;
}
else
{
lean_object* v_monadInfo_2329_; lean_object* v_m_2330_; lean_object* v___x_2331_; lean_object* v___y_2332_; uint8_t v___y_2333_; 
v_monadInfo_2329_ = lean_ctor_get(v_a_2301_, 0);
v_m_2330_ = lean_ctor_get(v_monadInfo_2329_, 0);
v___x_2331_ = lean_array_fget_borrowed(v_fst_2323_, v___x_2324_);
lean_inc_ref(v_m_2330_);
lean_inc(v___x_2331_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_2331_, v_m_2330_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
v___y_2332_ = _res.v0;
v___y_2333_ = _res.v1;
}
if (v___y_2333_ == 0)
{
uint8_t v___x_2334_; 
v___x_2334_ = lean_unbox(v___y_2332_);
lean_dec(v___y_2332_);
if (v___x_2334_ == 0)
{
lean_object* v___x_2335_; uint8_t v_tag_2336_; 
lean_dec(v_fst_2323_);
lean_dec(v___y_2316_);
v___x_2335_ = lean_box(0);
v_tag_2336_ = 0;
struct lean_results_1 _res = {v___x_2335_, v_tag_2336_};
return _res;
}
else
{
lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___y_2339_; uint8_t v___y_2340_; 
v___x_2337_ = l_Lean_mkAppN(v___y_2316_, v_fst_2323_);
v___x_2338_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_2337_, v___x_2338_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
v___y_2339_ = _res.v0;
v___y_2340_ = _res.v1;
}
if (v___y_2340_ == 0)
{
if (lean_obj_tag(v___y_2339_) == 1)
{
lean_object* v___x_2342_; uint8_t v_isShared_2343_; uint8_t v_isSharedCheck_2356_; 
v_isSharedCheck_2356_ = !lean_is_exclusive(v___y_2339_);
if (v_isSharedCheck_2356_ == 0)
{
lean_object* v_unused_2357_; 
v_unused_2357_ = lean_ctor_get(v___y_2339_, 0);
lean_dec(v_unused_2357_);
v___x_2342_ = v___y_2339_;
v_isShared_2343_ = v_isSharedCheck_2356_;
goto v_resetjp_2341_;
}
else
{
lean_dec(v___y_2339_);
v___x_2342_ = lean_box(0);
v_isShared_2343_ = v_isSharedCheck_2356_;
goto v_resetjp_2341_;
}
v_resetjp_2341_:
{
lean_object* v___x_2344_; uint8_t v___x_2345_; 
v___x_2344_ = lean_unsigned_to_nat(1u);
v___x_2345_ = lean_nat_dec_lt(v___x_2344_, v___x_2325_);
if (v___x_2345_ == 0)
{
uint8_t v_tag_2346_; 
lean_del_object(v___x_2342_);
lean_dec(v_fst_2323_);
v_tag_2346_ = 0;
struct lean_results_1 _res = {v___x_2338_, v_tag_2346_};
return _res;
}
else
{
lean_object* v___x_2347_; lean_object* v___y_2348_; uint8_t v___y_2349_; uint8_t v___x_2350_; 
v___x_2347_ = lean_array_fget(v_fst_2323_, v___x_2344_);
lean_dec(v_fst_2323_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___redArg(v___x_2347_, v_a_2305_);
v___y_2348_ = _res.v0;
v___y_2349_ = _res.v1;
}
v___x_2350_ = l_Lean_Expr_hasExprMVar(v___y_2348_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2352_; 
if (v_isShared_2343_ == 0)
{
lean_ctor_set(v___x_2342_, 0, v___y_2348_);
v___x_2352_ = v___x_2342_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2354_; 
v_reuseFailAlloc_2354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2354_, 0, v___y_2348_);
v___x_2352_ = v_reuseFailAlloc_2354_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
uint8_t v_tag_2353_; 
v_tag_2353_ = 0;
struct lean_results_1 _res = {v___x_2352_, v_tag_2353_};
return _res;
}
}
else
{
uint8_t v_tag_2355_; 
lean_dec(v___y_2348_);
lean_del_object(v___x_2342_);
v_tag_2355_ = 0;
struct lean_results_1 _res = {v___x_2338_, v_tag_2355_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2358_; 
lean_dec(v___y_2339_);
lean_dec(v_fst_2323_);
v_tag_2358_ = 0;
struct lean_results_1 _res = {v___x_2338_, v_tag_2358_};
return _res;
}
}
else
{
uint8_t v_tag_2359_; 
lean_dec(v_fst_2323_);
v_tag_2359_ = 1;
struct lean_results_1 _res = {v___y_2339_, v_tag_2359_};
return _res;
}
}
}
else
{
uint8_t v_tag_2360_; 
lean_dec(v_fst_2323_);
lean_dec(v___y_2316_);
v_tag_2360_ = 1;
struct lean_results_1 _res = {v___y_2332_, v_tag_2360_};
return _res;
}
}
}
else
{
uint8_t v_tag_2361_; 
lean_dec(v___y_2316_);
v_tag_2361_ = 1;
struct lean_results_1 _res = {v___y_2321_, v_tag_2361_};
return _res;
}
}
else
{
lean_object* v_a_2362_; uint8_t v_tag_2363_; 
lean_dec(v___y_2316_);
v_a_2362_ = lean_ctor_get(v___x_2318_, 0);
lean_inc(v_a_2362_);
lean_dec_ref_known(v___x_2318_, 1);
v_tag_2363_ = 1;
struct lean_results_1 _res = {v_a_2362_, v_tag_2363_};
return _res;
}
}
else
{
uint8_t v_tag_2364_; 
v_tag_2364_ = 1;
struct lean_results_1 _res = {v___y_2316_, v_tag_2364_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f___boxed(lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_){
_start:
{
lean_object* v_res_2373_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f(v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_);
v_res_2373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2373_, 0, _res.v0);
}
lean_dec(v_a_2371_);
lean_dec_ref(v_a_2370_);
lean_dec(v_a_2369_);
lean_dec_ref(v_a_2368_);
lean_dec(v_a_2367_);
lean_dec_ref(v_a_2366_);
lean_dec_ref(v_a_2365_);
return v_res_2373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0_spec__1(lean_object* v_msgData_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_){
_start:
{
lean_object* v___x_2380_; lean_object* v_env_2381_; uint8_t v___x_2382_; lean_object* v_env_2383_; lean_object* v___x_2384_; lean_object* v_toCold_2385_; lean_object* v_mctx_2386_; lean_object* v_lctx_2387_; lean_object* v_options_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; uint8_t v_tag_2391_; 
v___x_2380_ = lean_st_ref_get(v___y_2378_);
v_env_2381_ = lean_ctor_get(v___x_2380_, 0);
lean_inc_ref(v_env_2381_);
lean_dec(v___x_2380_);
v___x_2382_ = 0;
v_env_2383_ = l_Lean_Environment_setRecordingDeps(v_env_2381_, v___x_2382_);
v___x_2384_ = lean_st_ref_get(v___y_2376_);
v_toCold_2385_ = lean_ctor_get(v___y_2377_, 0);
v_mctx_2386_ = lean_ctor_get(v___x_2384_, 0);
lean_inc_ref(v_mctx_2386_);
lean_dec(v___x_2384_);
v_lctx_2387_ = lean_ctor_get(v___y_2375_, 2);
v_options_2388_ = lean_ctor_get(v_toCold_2385_, 2);
lean_inc_ref(v_options_2388_);
lean_inc_ref(v_lctx_2387_);
v___x_2389_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2389_, 0, v_env_2383_);
lean_ctor_set(v___x_2389_, 1, v_mctx_2386_);
lean_ctor_set(v___x_2389_, 2, v_lctx_2387_);
lean_ctor_set(v___x_2389_, 3, v_options_2388_);
v___x_2390_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2390_, 0, v___x_2389_);
lean_ctor_set(v___x_2390_, 1, v_msgData_2374_);
v_tag_2391_ = 0;
struct lean_results_1 _res = {v___x_2390_, v_tag_2391_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_){
_start:
{
lean_object* v_res_2398_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0_spec__1(v_msgData_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
v_res_2398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2398_, 0, _res.v0);
}
lean_dec(v___y_2396_);
lean_dec_ref(v___y_2395_);
lean_dec(v___y_2394_);
lean_dec_ref(v___y_2393_);
return v_res_2398_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___redArg(lean_object* v_msg_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_){
_start:
{
lean_object* v_ref_2405_; lean_object* v___y_2406_; uint8_t v___y_2407_; lean_object* v___x_2408_; uint8_t v_tag_2409_; 
v_ref_2405_ = lean_ctor_get(v___y_2402_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0_spec__1(v_msg_2399_, v___y_2400_, v___y_2401_, v___y_2402_, v___y_2403_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
lean_inc(v_ref_2405_);
v___x_2408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2408_, 0, v_ref_2405_);
lean_ctor_set(v___x_2408_, 1, v___y_2406_);
v_tag_2409_ = 1;
struct lean_results_1 _res = {v___x_2408_, v_tag_2409_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___redArg___boxed(lean_object* v_msg_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
lean_object* v_res_2416_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___redArg(v_msg_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_);
v_res_2416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2416_, 0, _res.v0);
}
lean_dec(v___y_2414_);
lean_dec_ref(v___y_2413_);
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
return v_res_2416_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(lean_object* v_ref_2417_, lean_object* v_msg_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_, lean_object* v___y_2424_, lean_object* v___y_2425_){
_start:
{
lean_object* v_toCold_2427_; lean_object* v_currRecDepth_2428_; lean_object* v_ref_2429_; uint16_t v_optionFlags_2430_; uint8_t v_suppressElabErrors_2431_; uint8_t v_checkDeprecated_2432_; uint8_t v_isRecordingDeps_2433_; lean_object* v_ref_2434_; lean_object* v___x_2435_; lean_object* v___y_2436_; uint8_t v___y_2437_; 
v_toCold_2427_ = lean_ctor_get(v___y_2424_, 0);
v_currRecDepth_2428_ = lean_ctor_get(v___y_2424_, 1);
v_ref_2429_ = lean_ctor_get(v___y_2424_, 2);
v_optionFlags_2430_ = lean_ctor_get_uint16(v___y_2424_, sizeof(void*)*3);
v_suppressElabErrors_2431_ = lean_ctor_get_uint8(v___y_2424_, sizeof(void*)*3 + 2);
v_checkDeprecated_2432_ = lean_ctor_get_uint8(v___y_2424_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2433_ = lean_ctor_get_uint8(v___y_2424_, sizeof(void*)*3 + 4);
v_ref_2434_ = l_Lean_replaceRef(v_ref_2417_, v_ref_2429_);
lean_inc(v_currRecDepth_2428_);
lean_inc_ref(v_toCold_2427_);
v___x_2435_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2435_, 0, v_toCold_2427_);
lean_ctor_set(v___x_2435_, 1, v_currRecDepth_2428_);
lean_ctor_set(v___x_2435_, 2, v_ref_2434_);
lean_ctor_set_uint16(v___x_2435_, sizeof(void*)*3, v_optionFlags_2430_);
lean_ctor_set_uint8(v___x_2435_, sizeof(void*)*3 + 2, v_suppressElabErrors_2431_);
lean_ctor_set_uint8(v___x_2435_, sizeof(void*)*3 + 3, v_checkDeprecated_2432_);
lean_ctor_set_uint8(v___x_2435_, sizeof(void*)*3 + 4, v_isRecordingDeps_2433_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___redArg(v_msg_2418_, v___y_2422_, v___y_2423_, v___x_2435_, v___y_2425_);
v___y_2436_ = _res.v0;
v___y_2437_ = _res.v1;
}
lean_dec_ref_known(v___x_2435_, 3);
struct lean_results_1 _res = {v___y_2436_, v___y_2437_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg___boxed(lean_object* v_ref_2438_, lean_object* v_msg_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_){
_start:
{
lean_object* v_res_2448_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(v_ref_2438_, v_msg_2439_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_);
v_res_2448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2448_, 0, _res.v0);
}
lean_dec(v___y_2446_);
lean_dec_ref(v___y_2445_);
lean_dec(v___y_2444_);
lean_dec_ref(v___y_2443_);
lean_dec(v___y_2442_);
lean_dec_ref(v___y_2441_);
lean_dec_ref(v___y_2440_);
lean_dec(v_ref_2438_);
return v_res_2448_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1(void){
_start:
{
lean_object* v___x_2450_; lean_object* v___x_2451_; 
v___x_2450_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__0));
v___x_2451_ = l_Lean_stringToMessageData(v___x_2450_);
return v___x_2451_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__3(void){
_start:
{
lean_object* v___x_2453_; lean_object* v___x_2454_; 
v___x_2453_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__2));
v___x_2454_ = l_Lean_stringToMessageData(v___x_2453_);
return v___x_2454_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__5(void){
_start:
{
lean_object* v___x_2456_; lean_object* v___x_2457_; 
v___x_2456_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__4));
v___x_2457_ = l_Lean_stringToMessageData(v___x_2456_);
return v___x_2457_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__7(void){
_start:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
v___x_2459_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__6));
v___x_2460_ = l_Lean_stringToMessageData(v___x_2459_);
return v___x_2460_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__9(void){
_start:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; 
v___x_2462_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__8));
v___x_2463_ = l_Lean_stringToMessageData(v___x_2462_);
return v___x_2463_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__11(void){
_start:
{
lean_object* v___x_2465_; lean_object* v___x_2466_; 
v___x_2465_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__10));
v___x_2466_ = l_Lean_stringToMessageData(v___x_2465_);
return v___x_2466_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__13(void){
_start:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; 
v___x_2468_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__12));
v___x_2469_ = l_Lean_stringToMessageData(v___x_2468_);
return v___x_2469_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__15(void){
_start:
{
lean_object* v___x_2471_; lean_object* v___x_2472_; 
v___x_2471_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__14));
v___x_2472_ = l_Lean_stringToMessageData(v___x_2471_);
return v___x_2472_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders(lean_object* v_ref_2473_, lean_object* v_what_2474_, lean_object* v_binders_2475_, lean_object* v_pred_x3f_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_){
_start:
{
lean_object* v___y_2486_; lean_object* v___y_2487_; lean_object* v___x_2501_; uint8_t v___x_2502_; 
v___x_2501_ = lean_unsigned_to_nat(0u);
v___x_2502_ = lean_nat_dec_eq(v_binders_2475_, v___x_2501_);
if (v___x_2502_ == 0)
{
if (lean_obj_tag(v_pred_x3f_2476_) == 1)
{
lean_object* v_val_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2530_; 
v_val_2503_ = lean_ctor_get(v_pred_x3f_2476_, 0);
v_isSharedCheck_2530_ = !lean_is_exclusive(v_pred_x3f_2476_);
if (v_isSharedCheck_2530_ == 0)
{
v___x_2505_ = v_pred_x3f_2476_;
v_isShared_2506_ = v_isSharedCheck_2530_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_val_2503_);
lean_dec(v_pred_x3f_2476_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2530_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v_arity_2507_; uint8_t v___x_2508_; 
v_arity_2507_ = l_Lean_Expr_getForallArity(v_val_2503_);
v___x_2508_ = lean_nat_dec_lt(v_arity_2507_, v_binders_2475_);
if (v___x_2508_ == 0)
{
lean_object* v___x_2509_; uint8_t v_tag_2510_; 
lean_dec(v_arity_2507_);
lean_del_object(v___x_2505_);
lean_dec_ref(v_what_2474_);
v___x_2509_ = lean_box(0);
v_tag_2510_ = 0;
struct lean_results_1 _res = {v___x_2509_, v_tag_2510_};
return _res;
}
else
{
lean_object* v___x_2511_; lean_object* v___y_2513_; uint8_t v___x_2523_; 
v___x_2511_ = lean_unsigned_to_nat(1u);
v___x_2523_ = lean_nat_dec_eq(v_arity_2507_, v___x_2511_);
if (v___x_2523_ == 0)
{
lean_object* v___x_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2524_ = l_Nat_reprFast(v_arity_2507_);
lean_dec(v_arity_2507_);
v___x_2525_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2525_, 0, v___x_2524_);
v___x_2526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2526_, 0, v___x_2525_);
v___x_2527_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__13, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__13_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__13);
v___x_2528_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2528_, 0, v___x_2526_);
lean_ctor_set(v___x_2528_, 1, v___x_2527_);
v___y_2513_ = v___x_2528_;
goto v___jp_2512_;
}
else
{
lean_object* v___x_2529_; 
lean_dec(v_arity_2507_);
v___x_2529_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__15, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__15_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__15);
v___y_2513_ = v___x_2529_;
goto v___jp_2512_;
}
v___jp_2512_:
{
uint8_t v___x_2514_; 
v___x_2514_ = lean_nat_dec_eq(v_binders_2475_, v___x_2511_);
if (v___x_2514_ == 0)
{
lean_object* v___x_2515_; lean_object* v___x_2517_; 
v___x_2515_ = l_Nat_reprFast(v_binders_2475_);
if (v_isShared_2506_ == 0)
{
lean_ctor_set_tag(v___x_2505_, 3);
lean_ctor_set(v___x_2505_, 0, v___x_2515_);
v___x_2517_ = v___x_2505_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v___x_2515_);
v___x_2517_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; 
v___x_2518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2517_);
v___x_2519_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__9, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__9_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__9);
v___x_2520_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2520_, 0, v___x_2518_);
lean_ctor_set(v___x_2520_, 1, v___x_2519_);
v___y_2486_ = v___y_2513_;
v___y_2487_ = v___x_2520_;
goto v___jp_2485_;
}
}
else
{
lean_object* v___x_2522_; 
lean_del_object(v___x_2505_);
v___x_2522_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__11, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__11_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__11);
v___y_2486_ = v___y_2513_;
v___y_2487_ = v___x_2522_;
goto v___jp_2485_;
}
}
}
}
}
else
{
lean_object* v___x_2531_; uint8_t v_tag_2532_; 
lean_dec(v_pred_x3f_2476_);
lean_dec_ref(v_what_2474_);
v___x_2531_ = lean_box(0);
v_tag_2532_ = 0;
struct lean_results_1 _res = {v___x_2531_, v_tag_2532_};
return _res;
}
}
else
{
lean_object* v___x_2533_; uint8_t v_tag_2534_; 
lean_dec(v_pred_x3f_2476_);
lean_dec_ref(v_what_2474_);
v___x_2533_ = lean_box(0);
v_tag_2534_ = 0;
struct lean_results_1 _res = {v___x_2533_, v_tag_2534_};
return _res;
}
v___jp_2485_:
{
lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; 
v___x_2488_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1);
v___x_2489_ = l_Lean_stringToMessageData(v_what_2474_);
v___x_2490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2490_, 0, v___x_2488_);
lean_ctor_set(v___x_2490_, 1, v___x_2489_);
v___x_2491_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__3, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__3_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__3);
v___x_2492_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2492_, 0, v___x_2490_);
lean_ctor_set(v___x_2492_, 1, v___x_2491_);
v___x_2493_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2493_, 0, v___x_2492_);
lean_ctor_set(v___x_2493_, 1, v___y_2486_);
v___x_2494_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__5, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__5_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__5);
v___x_2495_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2495_, 0, v___x_2493_);
lean_ctor_set(v___x_2495_, 1, v___x_2494_);
v___x_2496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2496_, 0, v___x_2495_);
lean_ctor_set(v___x_2496_, 1, v___y_2487_);
v___x_2497_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__7, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__7_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__7);
v___x_2498_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2498_, 0, v___x_2496_);
lean_ctor_set(v___x_2498_, 1, v___x_2497_);
return l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(v_ref_2473_, v___x_2498_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___boxed(lean_object* v_ref_2535_, lean_object* v_what_2536_, lean_object* v_binders_2537_, lean_object* v_pred_x3f_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_){
_start:
{
lean_object* v_res_2547_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders(v_ref_2535_, v_what_2536_, v_binders_2537_, v_pred_x3f_2538_, v_a_2539_, v_a_2540_, v_a_2541_, v_a_2542_, v_a_2543_, v_a_2544_, v_a_2545_);
v_res_2547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2547_, 0, _res.v0);
}
lean_dec(v_a_2545_);
lean_dec_ref(v_a_2544_);
lean_dec(v_a_2543_);
lean_dec_ref(v_a_2542_);
lean_dec(v_a_2541_);
lean_dec_ref(v_a_2540_);
lean_dec_ref(v_a_2539_);
lean_dec(v_binders_2537_);
lean_dec(v_ref_2535_);
return v_res_2547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0(lean_object* v_00_u03b1_2548_, lean_object* v_ref_2549_, lean_object* v_msg_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(v_ref_2549_, v_msg_2550_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___boxed(lean_object* v_00_u03b1_2561_, lean_object* v_ref_2562_, lean_object* v_msg_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_){
_start:
{
lean_object* v_res_2572_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0(v_00_u03b1_2561_, v_ref_2562_, v_msg_2563_, v___y_2564_, v___y_2565_, v___y_2566_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_);
v_res_2572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2572_, 0, _res.v0);
}
lean_dec(v___y_2570_);
lean_dec_ref(v___y_2569_);
lean_dec(v___y_2568_);
lean_dec_ref(v___y_2567_);
lean_dec(v___y_2566_);
lean_dec_ref(v___y_2565_);
lean_dec_ref(v___y_2564_);
lean_dec(v_ref_2562_);
return v_res_2572_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0(lean_object* v_00_u03b1_2573_, lean_object* v_msg_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___redArg(v_msg_2574_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2585_, lean_object* v_msg_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_){
_start:
{
lean_object* v_res_2595_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0(v_00_u03b1_2585_, v_msg_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_);
v_res_2595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2595_, 0, _res.v0);
}
lean_dec(v___y_2593_);
lean_dec_ref(v___y_2592_);
lean_dec(v___y_2591_);
lean_dec_ref(v___y_2590_);
lean_dec(v___y_2589_);
lean_dec_ref(v___y_2588_);
lean_dec_ref(v___y_2587_);
return v_res_2595_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___lam__0(uint8_t v___x_2596_, lean_object* v_____do__lift_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_){
_start:
{
lean_object* v___x_2606_; uint8_t v_tag_2607_; 
v___x_2606_ = l_Lean_SourceInfo_fromRef(v_____do__lift_2597_, v___x_2596_);
v_tag_2607_ = 0;
struct lean_results_1 _res = {v___x_2606_, v_tag_2607_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___lam__0___boxed(lean_object* v___x_2608_, lean_object* v_____do__lift_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_){
_start:
{
uint8_t v___x_11061__boxed_2618_; lean_object* v_res_2619_; 
v___x_11061__boxed_2618_ = lean_unbox(v___x_2608_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___lam__0(v___x_11061__boxed_2618_, v_____do__lift_2609_, v___y_2610_, v___y_2611_, v___y_2612_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
v_res_2619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2619_, 0, _res.v0);
}
lean_dec(v___y_2616_);
lean_dec_ref(v___y_2615_);
lean_dec(v___y_2614_);
lean_dec_ref(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec_ref(v___y_2611_);
lean_dec_ref(v___y_2610_);
lean_dec(v_____do__lift_2609_);
return v_res_2619_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg(lean_object* v___x_2627_, lean_object* v_as_2628_, size_t v_i_2629_, size_t v_stop_2630_, lean_object* v_b_2631_, lean_object* v___y_2632_){
_start:
{
uint8_t v___x_2634_; 
v___x_2634_ = lean_usize_dec_eq(v_i_2629_, v_stop_2630_);
if (v___x_2634_ == 0)
{
lean_object* v_ref_2635_; lean_object* v___x_2636_; uint8_t v___x_2637_; size_t v___x_2638_; size_t v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v_ref_2635_ = lean_ctor_get(v___y_2632_, 2);
v___x_2636_ = lean_unsigned_to_nat(0u);
v___x_2637_ = lean_nat_dec_eq(v___x_2627_, v___x_2636_);
v___x_2638_ = ((size_t)1ULL);
v___x_2639_ = lean_usize_sub(v_i_2629_, v___x_2638_);
v___x_2640_ = lean_array_uget_borrowed(v_as_2628_, v___x_2639_);
v___x_2641_ = l_Lean_SourceInfo_fromRef(v_ref_2635_, v___x_2637_);
v___x_2642_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__1));
v___x_2643_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___closed__2));
lean_inc(v___x_2641_);
v___x_2644_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2641_);
lean_ctor_set(v___x_2644_, 1, v___x_2643_);
lean_inc(v___x_2640_);
v___x_2645_ = l_Lean_Syntax_node3(v___x_2641_, v___x_2642_, v___x_2640_, v___x_2644_, v_b_2631_);
v_i_2629_ = v___x_2639_;
v_b_2631_ = v___x_2645_;
goto _start;
}
else
{
uint8_t v_tag_2648_; 
v_tag_2648_ = 0;
struct lean_results_1 _res = {v_b_2631_, v_tag_2648_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg___boxed(lean_object* v___x_2649_, lean_object* v_as_2650_, lean_object* v_i_2651_, lean_object* v_stop_2652_, lean_object* v_b_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_){
_start:
{
size_t v_i_boxed_2656_; size_t v_stop_boxed_2657_; lean_object* v_res_2658_; 
v_i_boxed_2656_ = lean_unbox_usize(v_i_2651_);
lean_dec(v_i_2651_);
v_stop_boxed_2657_ = lean_unbox_usize(v_stop_2652_);
lean_dec(v_stop_2652_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg(v___x_2649_, v_as_2650_, v_i_boxed_2656_, v_stop_boxed_2657_, v_b_2653_, v___y_2654_);
v_res_2658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2658_, 0, _res.v0);
}
lean_dec_ref(v___y_2654_);
lean_dec_ref(v_as_2650_);
lean_dec(v___x_2649_);
return v_res_2658_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___redArg(lean_object* v___x_2659_, size_t v_sz_2660_, size_t v_i_2661_, lean_object* v_b_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_){
_start:
{
uint8_t v___x_2670_; 
v___x_2670_ = lean_usize_dec_lt(v_i_2661_, v_sz_2660_);
if (v___x_2670_ == 0)
{
uint8_t v_tag_2671_; 
lean_dec(v___x_2659_);
v_tag_2671_ = 0;
struct lean_results_1 _res = {v_b_2662_, v_tag_2671_};
return _res;
}
else
{
lean_object* v_snd_2672_; lean_object* v___x_2674_; uint8_t v_isShared_2675_; uint8_t v_isSharedCheck_2714_; 
v_snd_2672_ = lean_ctor_get(v_b_2662_, 1);
v_isSharedCheck_2714_ = !lean_is_exclusive(v_b_2662_);
if (v_isSharedCheck_2714_ == 0)
{
lean_object* v_unused_2715_; 
v_unused_2715_ = lean_ctor_get(v_b_2662_, 0);
lean_dec(v_unused_2715_);
v___x_2674_ = v_b_2662_;
v_isShared_2675_ = v_isSharedCheck_2714_;
goto v_resetjp_2673_;
}
else
{
lean_inc(v_snd_2672_);
lean_dec(v_b_2662_);
v___x_2674_ = lean_box(0);
v_isShared_2675_ = v_isSharedCheck_2714_;
goto v_resetjp_2673_;
}
v_resetjp_2673_:
{
lean_object* v_snd_2676_; 
v_snd_2676_ = lean_ctor_get(v_snd_2672_, 1);
lean_inc(v_snd_2676_);
if (lean_obj_tag(v_snd_2676_) == 7)
{
lean_object* v_fst_2677_; lean_object* v___x_2679_; uint8_t v_isShared_2680_; uint8_t v_isSharedCheck_2698_; 
v_fst_2677_ = lean_ctor_get(v_snd_2672_, 0);
v_isSharedCheck_2698_ = !lean_is_exclusive(v_snd_2672_);
if (v_isSharedCheck_2698_ == 0)
{
lean_object* v_unused_2699_; 
v_unused_2699_ = lean_ctor_get(v_snd_2672_, 1);
lean_dec(v_unused_2699_);
v___x_2679_ = v_snd_2672_;
v_isShared_2680_ = v_isSharedCheck_2698_;
goto v_resetjp_2678_;
}
else
{
lean_inc(v_fst_2677_);
lean_dec(v_snd_2672_);
v___x_2679_ = lean_box(0);
v_isShared_2680_ = v_isSharedCheck_2698_;
goto v_resetjp_2678_;
}
v_resetjp_2678_:
{
lean_object* v_binderType_2681_; lean_object* v_body_2682_; lean_object* v___x_2683_; lean_object* v___y_2684_; uint8_t v___y_2685_; 
v_binderType_2681_ = lean_ctor_get(v_snd_2676_, 1);
lean_inc_ref(v_binderType_2681_);
v_body_2682_ = lean_ctor_get(v_snd_2676_, 2);
lean_inc_ref(v_body_2682_);
lean_dec_ref_known(v_snd_2676_, 3);
v___x_2683_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_binderType_2681_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_);
v___y_2684_ = _res.v0;
v___y_2685_ = _res.v1;
}
if (v___y_2685_ == 0)
{
lean_object* v___x_2686_; lean_object* v___x_2688_; 
v___x_2686_ = lean_array_push(v_fst_2677_, v___y_2684_);
if (v_isShared_2680_ == 0)
{
lean_ctor_set(v___x_2679_, 1, v_body_2682_);
lean_ctor_set(v___x_2679_, 0, v___x_2686_);
v___x_2688_ = v___x_2679_;
goto v_reusejp_2687_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v___x_2686_);
lean_ctor_set(v_reuseFailAlloc_2696_, 1, v_body_2682_);
v___x_2688_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2687_;
}
v_reusejp_2687_:
{
lean_object* v___x_2690_; 
if (v_isShared_2675_ == 0)
{
lean_ctor_set(v___x_2674_, 1, v___x_2688_);
lean_ctor_set(v___x_2674_, 0, v___x_2683_);
v___x_2690_ = v___x_2674_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v___x_2683_);
lean_ctor_set(v_reuseFailAlloc_2695_, 1, v___x_2688_);
v___x_2690_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
size_t v___x_2691_; size_t v___x_2692_; 
v___x_2691_ = ((size_t)1ULL);
v___x_2692_ = lean_usize_add(v_i_2661_, v___x_2691_);
v_i_2661_ = v___x_2692_;
v_b_2662_ = v___x_2690_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2697_; 
lean_dec_ref(v_body_2682_);
lean_del_object(v___x_2679_);
lean_dec(v_fst_2677_);
lean_del_object(v___x_2674_);
lean_dec(v___x_2659_);
v_tag_2697_ = 1;
struct lean_results_1 _res = {v___y_2684_, v_tag_2697_};
return _res;
}
}
}
else
{
lean_object* v_fst_2700_; lean_object* v___x_2702_; uint8_t v_isShared_2703_; uint8_t v_isSharedCheck_2712_; 
v_fst_2700_ = lean_ctor_get(v_snd_2672_, 0);
v_isSharedCheck_2712_ = !lean_is_exclusive(v_snd_2672_);
if (v_isSharedCheck_2712_ == 0)
{
lean_object* v_unused_2713_; 
v_unused_2713_ = lean_ctor_get(v_snd_2672_, 1);
lean_dec(v_unused_2713_);
v___x_2702_ = v_snd_2672_;
v_isShared_2703_ = v_isSharedCheck_2712_;
goto v_resetjp_2701_;
}
else
{
lean_inc(v_fst_2700_);
lean_dec(v_snd_2672_);
v___x_2702_ = lean_box(0);
v_isShared_2703_ = v_isSharedCheck_2712_;
goto v_resetjp_2701_;
}
v_resetjp_2701_:
{
lean_object* v___x_2704_; lean_object* v___x_2706_; 
v___x_2704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2659_);
if (v_isShared_2703_ == 0)
{
v___x_2706_ = v___x_2702_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2711_; 
v_reuseFailAlloc_2711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2711_, 0, v_fst_2700_);
lean_ctor_set(v_reuseFailAlloc_2711_, 1, v_snd_2676_);
v___x_2706_ = v_reuseFailAlloc_2711_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
lean_object* v___x_2708_; 
if (v_isShared_2675_ == 0)
{
lean_ctor_set(v___x_2674_, 1, v___x_2706_);
lean_ctor_set(v___x_2674_, 0, v___x_2704_);
v___x_2708_ = v___x_2674_;
goto v_reusejp_2707_;
}
else
{
lean_object* v_reuseFailAlloc_2710_; 
v_reuseFailAlloc_2710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2710_, 0, v___x_2704_);
lean_ctor_set(v_reuseFailAlloc_2710_, 1, v___x_2706_);
v___x_2708_ = v_reuseFailAlloc_2710_;
goto v_reusejp_2707_;
}
v_reusejp_2707_:
{
uint8_t v_tag_2709_; 
v_tag_2709_ = 0;
struct lean_results_1 _res = {v___x_2708_, v_tag_2709_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___redArg___boxed(lean_object* v___x_2716_, lean_object* v_sz_2717_, lean_object* v_i_2718_, lean_object* v_b_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
size_t v_sz_boxed_2727_; size_t v_i_boxed_2728_; lean_object* v_res_2729_; 
v_sz_boxed_2727_ = lean_unbox_usize(v_sz_2717_);
lean_dec(v_sz_2717_);
v_i_boxed_2728_ = lean_unbox_usize(v_i_2718_);
lean_dec(v_i_2718_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___redArg(v___x_2716_, v_sz_boxed_2727_, v_i_boxed_2728_, v_b_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, v___y_2725_);
v_res_2729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2729_, 0, _res.v0);
}
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
lean_dec(v___y_2721_);
lean_dec_ref(v___y_2720_);
return v_res_2729_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun(lean_object* v_binders_2779_, lean_object* v_body_2780_, lean_object* v_pred_x3f_2781_, lean_object* v_a_2782_, lean_object* v_a_2783_, lean_object* v_a_2784_, lean_object* v_a_2785_, lean_object* v_a_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_){
_start:
{
lean_object* v___x_2790_; lean_object* v___x_2791_; uint8_t v___x_2792_; 
v___x_2790_ = lean_array_get_size(v_binders_2779_);
v___x_2791_ = lean_unsigned_to_nat(0u);
v___x_2792_ = lean_nat_dec_eq(v___x_2790_, v___x_2791_);
if (v___x_2792_ == 0)
{
lean_object* v_toCold_2793_; lean_object* v_ref_2794_; lean_object* v___y_2795_; uint8_t v___y_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v_a_2811_; 
v_toCold_2793_ = lean_ctor_get(v_a_2787_, 0);
v_ref_2794_ = lean_ctor_get(v_a_2787_, 2);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___lam__0(v___x_2792_, v_ref_2794_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_, v_a_2787_, v_a_2788_);
v___y_2795_ = _res.v0;
v___y_2796_ = _res.v1;
}
v___x_2797_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__0));
v___x_2798_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1));
lean_inc_n(v___y_2795_, 5);
v___x_2799_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2799_, 0, v___y_2795_);
lean_ctor_set(v___x_2799_, 1, v___x_2797_);
v___x_2800_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3));
v___x_2801_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_2802_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_2803_ = l_Array_append___redArg(v___x_2802_, v_binders_2779_);
v___x_2804_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2804_, 0, v___y_2795_);
lean_ctor_set(v___x_2804_, 1, v___x_2801_);
lean_ctor_set(v___x_2804_, 2, v___x_2803_);
v___x_2805_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2805_, 0, v___y_2795_);
lean_ctor_set(v___x_2805_, 1, v___x_2801_);
lean_ctor_set(v___x_2805_, 2, v___x_2802_);
v___x_2806_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_2807_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2807_, 0, v___y_2795_);
lean_ctor_set(v___x_2807_, 1, v___x_2806_);
v___x_2808_ = l_Lean_Syntax_node4(v___y_2795_, v___x_2800_, v___x_2804_, v___x_2805_, v___x_2807_, v_body_2780_);
v___x_2809_ = l_Lean_Syntax_node2(v___y_2795_, v___x_2798_, v___x_2799_, v___x_2808_);
if (lean_obj_tag(v_pred_x3f_2781_) == 1)
{
lean_object* v_val_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; size_t v_sz_2840_; size_t v___x_2841_; lean_object* v___y_2842_; uint8_t v___y_2843_; 
v_val_2835_ = lean_ctor_get(v_pred_x3f_2781_, 0);
v___x_2836_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
v___x_2837_ = lean_box(0);
lean_inc(v_val_2835_);
v___x_2838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2838_, 0, v___x_2836_);
lean_ctor_set(v___x_2838_, 1, v_val_2835_);
v___x_2839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2837_);
lean_ctor_set(v___x_2839_, 1, v___x_2838_);
v_sz_2840_ = lean_array_size(v_binders_2779_);
v___x_2841_ = ((size_t)0ULL);
lean_inc(v___x_2809_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___redArg(v___x_2809_, v_sz_2840_, v___x_2841_, v___x_2839_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_, v_a_2787_, v_a_2788_);
v___y_2842_ = _res.v0;
v___y_2843_ = _res.v1;
}
if (v___y_2843_ == 0)
{
lean_object* v_fst_2844_; 
v_fst_2844_ = lean_ctor_get(v___y_2842_, 0);
if (!lean_is_scalar(v_fst_2844_))
{
lean_object* v_val_2865_; uint8_t v_tag_2866_; 
lean_inc_ref(v_fst_2844_);
lean_dec(v___y_2842_);
lean_dec(v___x_2809_);
v_val_2865_ = lean_ctor_get(v_fst_2844_, 0);
lean_inc(v_val_2865_);
lean_dec_ref_known(v_fst_2844_, 1);
v_tag_2866_ = 0;
struct lean_results_1 _res = {v_val_2865_, v_tag_2866_};
return _res;
}
else
{
lean_object* v_snd_2845_; lean_object* v_fst_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2863_; 
v_snd_2845_ = lean_ctor_get(v___y_2842_, 1);
lean_inc(v_snd_2845_);
lean_dec(v___y_2842_);
v_fst_2846_ = lean_ctor_get(v_snd_2845_, 0);
v_isSharedCheck_2863_ = !lean_is_exclusive(v_snd_2845_);
if (v_isSharedCheck_2863_ == 0)
{
lean_object* v_unused_2864_; 
v_unused_2864_ = lean_ctor_get(v_snd_2845_, 1);
lean_dec(v_unused_2864_);
v___x_2848_ = v_snd_2845_;
v_isShared_2849_ = v_isSharedCheck_2863_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_fst_2846_);
lean_dec(v_snd_2845_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2863_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___y_2850_; uint8_t v___y_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2855_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___lam__0(v___x_2792_, v_ref_2794_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_, v_a_2787_, v_a_2788_);
v___y_2850_ = _res.v0;
v___y_2851_ = _res.v1;
}
v___x_2852_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__10));
v___x_2853_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15));
lean_inc(v___y_2850_);
if (v_isShared_2849_ == 0)
{
lean_ctor_set_tag(v___x_2848_, 2);
lean_ctor_set(v___x_2848_, 1, v___x_2853_);
lean_ctor_set(v___x_2848_, 0, v___y_2850_);
v___x_2855_ = v___x_2848_;
goto v_reusejp_2854_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v___y_2850_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v___x_2853_);
v___x_2855_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2854_;
}
v_reusejp_2854_:
{
lean_object* v___x_2856_; lean_object* v___x_2857_; uint8_t v___x_2858_; 
v___x_2856_ = l_Lean_Syntax_node1(v___y_2850_, v___x_2852_, v___x_2855_);
v___x_2857_ = lean_array_get_size(v_fst_2846_);
v___x_2858_ = lean_nat_dec_lt(v___x_2791_, v___x_2857_);
if (v___x_2858_ == 0)
{
lean_dec(v_fst_2846_);
v_a_2811_ = v___x_2856_;
goto v___jp_2810_;
}
else
{
size_t v___x_2859_; lean_object* v___y_2860_; uint8_t v___y_2861_; 
v___x_2859_ = lean_usize_of_nat(v___x_2857_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg(v___x_2790_, v_fst_2846_, v___x_2859_, v___x_2841_, v___x_2856_, v_a_2787_);
v___y_2860_ = _res.v0;
v___y_2861_ = _res.v1;
}
lean_dec(v_fst_2846_);
if (v___y_2861_ == 0)
{
v_a_2811_ = v___y_2860_;
goto v___jp_2810_;
}
else
{
lean_dec(v___x_2809_);
struct lean_results_1 _res = {v___y_2860_, v___y_2861_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_2867_; 
lean_dec(v___x_2809_);
v_tag_2867_ = 1;
struct lean_results_1 _res = {v___y_2842_, v_tag_2867_};
return _res;
}
}
else
{
uint8_t v_tag_2868_; 
v_tag_2868_ = 0;
struct lean_results_1 _res = {v___x_2809_, v_tag_2868_};
return _res;
}
v___jp_2810_:
{
lean_object* v___y_2812_; uint8_t v___y_2813_; lean_object* v_quotContext_2814_; lean_object* v_currMacroScope_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; uint8_t v_tag_2834_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___lam__0(v___x_2792_, v_ref_2794_, v_a_2782_, v_a_2783_, v_a_2784_, v_a_2785_, v_a_2786_, v_a_2787_, v_a_2788_);
v___y_2812_ = _res.v0;
v___y_2813_ = _res.v1;
}
v_quotContext_2814_ = lean_ctor_get(v_toCold_2793_, 8);
v_currMacroScope_2815_ = lean_ctor_get(v_toCold_2793_, 9);
v___x_2816_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__5));
v___x_2817_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__6));
v___x_2818_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__61));
lean_inc_n(v___y_2812_, 7);
v___x_2819_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2819_, 0, v___y_2812_);
lean_ctor_set(v___x_2819_, 1, v___x_2818_);
v___x_2820_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__63));
v___x_2821_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__65);
v___x_2822_ = lean_box(0);
lean_inc(v_currMacroScope_2815_);
lean_inc(v_quotContext_2814_);
v___x_2823_ = l_Lean_addMacroScope(v_quotContext_2814_, v___x_2822_, v_currMacroScope_2815_);
v___x_2824_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__15));
v___x_2825_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2825_, 0, v___y_2812_);
lean_ctor_set(v___x_2825_, 1, v___x_2821_);
lean_ctor_set(v___x_2825_, 2, v___x_2823_);
lean_ctor_set(v___x_2825_, 3, v___x_2824_);
v___x_2826_ = l_Lean_Syntax_node1(v___y_2812_, v___x_2820_, v___x_2825_);
v___x_2827_ = l_Lean_Syntax_node2(v___y_2812_, v___x_2817_, v___x_2819_, v___x_2826_);
v___x_2828_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__8));
v___x_2829_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2829_, 0, v___y_2812_);
lean_ctor_set(v___x_2829_, 1, v___x_2828_);
v___x_2830_ = l_Lean_Syntax_node1(v___y_2812_, v___x_2801_, v_a_2811_);
v___x_2831_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__72));
v___x_2832_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2832_, 0, v___y_2812_);
lean_ctor_set(v___x_2832_, 1, v___x_2831_);
v___x_2833_ = l_Lean_Syntax_node5(v___y_2812_, v___x_2816_, v___x_2827_, v___x_2809_, v___x_2829_, v___x_2830_, v___x_2832_);
v_tag_2834_ = 0;
struct lean_results_1 _res = {v___x_2833_, v_tag_2834_};
return _res;
}
}
else
{
uint8_t v_tag_2869_; 
v_tag_2869_ = 0;
struct lean_results_1 _res = {v_body_2780_, v_tag_2869_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___boxed(lean_object* v_binders_2870_, lean_object* v_body_2871_, lean_object* v_pred_x3f_2872_, lean_object* v_a_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_){
_start:
{
lean_object* v_res_2881_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun(v_binders_2870_, v_body_2871_, v_pred_x3f_2872_, v_a_2873_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_, v_a_2878_, v_a_2879_);
v_res_2881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2881_, 0, _res.v0);
}
lean_dec(v_a_2879_);
lean_dec_ref(v_a_2878_);
lean_dec(v_a_2877_);
lean_dec_ref(v_a_2876_);
lean_dec(v_a_2875_);
lean_dec_ref(v_a_2874_);
lean_dec_ref(v_a_2873_);
lean_dec(v_pred_x3f_2872_);
lean_dec_ref(v_binders_2870_);
return v_res_2881_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0(lean_object* v___x_2882_, lean_object* v_as_2883_, size_t v_sz_2884_, size_t v_i_2885_, lean_object* v_b_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___redArg(v___x_2882_, v_sz_2884_, v_i_2885_, v_b_2886_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0___boxed(lean_object* v___x_2897_, lean_object* v_as_2898_, lean_object* v_sz_2899_, lean_object* v_i_2900_, lean_object* v_b_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
size_t v_sz_boxed_2910_; size_t v_i_boxed_2911_; lean_object* v_res_2912_; 
v_sz_boxed_2910_ = lean_unbox_usize(v_sz_2899_);
lean_dec(v_sz_2899_);
v_i_boxed_2911_ = lean_unbox_usize(v_i_2900_);
lean_dec(v_i_2900_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__0(v___x_2897_, v_as_2898_, v_sz_boxed_2910_, v_i_boxed_2911_, v_b_2901_, v___y_2902_, v___y_2903_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_);
v_res_2912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2912_, 0, _res.v0);
}
lean_dec(v___y_2908_);
lean_dec_ref(v___y_2907_);
lean_dec(v___y_2906_);
lean_dec_ref(v___y_2905_);
lean_dec(v___y_2904_);
lean_dec_ref(v___y_2903_);
lean_dec_ref(v___y_2902_);
lean_dec_ref(v_as_2898_);
return v_res_2912_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1(lean_object* v___x_2913_, lean_object* v_as_2914_, size_t v_i_2915_, size_t v_stop_2916_, lean_object* v_b_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_, lean_object* v___y_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___redArg(v___x_2913_, v_as_2914_, v_i_2915_, v_stop_2916_, v_b_2917_, v___y_2923_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1___boxed(lean_object* v___x_2928_, lean_object* v_as_2929_, lean_object* v_i_2930_, lean_object* v_stop_2931_, lean_object* v_b_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_){
_start:
{
size_t v_i_boxed_2941_; size_t v_stop_boxed_2942_; lean_object* v_res_2943_; 
v_i_boxed_2941_ = lean_unbox_usize(v_i_2930_);
lean_dec(v_i_2930_);
v_stop_boxed_2942_ = lean_unbox_usize(v_stop_2931_);
lean_dec(v_stop_2931_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun_spec__1(v___x_2928_, v_as_2929_, v_i_boxed_2941_, v_stop_boxed_2942_, v_b_2932_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
v_res_2943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2943_, 0, _res.v0);
}
lean_dec(v___y_2939_);
lean_dec_ref(v___y_2938_);
lean_dec(v___y_2937_);
lean_dec_ref(v___y_2936_);
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
lean_dec_ref(v___y_2933_);
lean_dec_ref(v_as_2929_);
lean_dec(v___x_2928_);
return v_res_2943_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___lam__0(lean_object* v_____do__lift_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_){
_start:
{
uint8_t v___x_2953_; lean_object* v___x_2954_; uint8_t v_tag_2955_; 
v___x_2953_ = 0;
v___x_2954_ = l_Lean_SourceInfo_fromRef(v_____do__lift_2944_, v___x_2953_);
v_tag_2955_ = 0;
struct lean_results_1 _res = {v___x_2954_, v_tag_2955_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___lam__0___boxed(lean_object* v_____do__lift_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_){
_start:
{
lean_object* v_res_2965_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___lam__0(v_____do__lift_2956_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_);
v_res_2965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2965_, 0, _res.v0);
}
lean_dec(v___y_2963_);
lean_dec_ref(v___y_2962_);
lean_dec(v___y_2961_);
lean_dec_ref(v___y_2960_);
lean_dec(v___y_2959_);
lean_dec_ref(v___y_2958_);
lean_dec_ref(v___y_2957_);
lean_dec(v_____do__lift_2956_);
return v_res_2965_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___redArg(lean_object* v_as_2966_, size_t v_sz_2967_, size_t v_i_2968_, lean_object* v_b_2969_){
_start:
{
uint8_t v___x_2971_; 
v___x_2971_ = lean_usize_dec_lt(v_i_2968_, v_sz_2967_);
if (v___x_2971_ == 0)
{
uint8_t v_tag_2972_; 
v_tag_2972_ = 0;
struct lean_results_1 _res = {v_b_2969_, v_tag_2972_};
return _res;
}
else
{
lean_object* v_a_2973_; lean_object* v_ident_2974_; lean_object* v___x_2975_; size_t v___x_2976_; size_t v___x_2977_; 
v_a_2973_ = lean_array_uget_borrowed(v_as_2966_, v_i_2968_);
v_ident_2974_ = lean_ctor_get(v_a_2973_, 0);
lean_inc(v_ident_2974_);
v___x_2975_ = lean_array_push(v_b_2969_, v_ident_2974_);
v___x_2976_ = ((size_t)1ULL);
v___x_2977_ = lean_usize_add(v_i_2968_, v___x_2976_);
v_i_2968_ = v___x_2977_;
v_b_2969_ = v___x_2975_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___redArg___boxed(lean_object* v_as_2980_, lean_object* v_sz_2981_, lean_object* v_i_2982_, lean_object* v_b_2983_, lean_object* v___y_2984_){
_start:
{
size_t v_sz_boxed_2985_; size_t v_i_boxed_2986_; lean_object* v_res_2987_; 
v_sz_boxed_2985_ = lean_unbox_usize(v_sz_2981_);
lean_dec(v_sz_2981_);
v_i_boxed_2986_ = lean_unbox_usize(v_i_2982_);
lean_dec(v_i_2982_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___redArg(v_as_2980_, v_sz_boxed_2985_, v_i_boxed_2986_, v_b_2983_);
v_res_2987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2987_, 0, _res.v0);
}
lean_dec_ref(v_as_2980_);
return v_res_2987_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat(lean_object* v_loopMutVars_2996_, uint8_t v_returnsEarly_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_){
_start:
{
lean_object* v_ref_3006_; lean_object* v_binders_3008_; lean_object* v___y_3009_; lean_object* v___y_3010_; lean_object* v___y_3011_; lean_object* v___y_3012_; lean_object* v___y_3013_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3047_; uint8_t v___y_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v_binders_3054_; lean_object* v___y_3055_; lean_object* v___y_3056_; lean_object* v___y_3057_; lean_object* v___y_3058_; lean_object* v___y_3059_; lean_object* v___y_3060_; lean_object* v___y_3061_; lean_object* v___x_3071_; 
v_ref_3006_ = lean_ctor_get(v_a_3003_, 2);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___lam__0(v_ref_3006_, v_a_2998_, v_a_2999_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_, v_a_3004_);
v___y_3047_ = _res.v0;
v___y_3048_ = _res.v1;
}
v___x_3049_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__10));
v___x_3050_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15));
lean_inc(v___y_3047_);
v___x_3051_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3051_, 0, v___y_3047_);
lean_ctor_set(v___x_3051_, 1, v___x_3050_);
v___x_3052_ = l_Lean_Syntax_node1(v___y_3047_, v___x_3049_, v___x_3051_);
v___x_3071_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
if (v_returnsEarly_2997_ == 0)
{
v_binders_3054_ = v___x_3071_;
v___y_3055_ = v_a_2998_;
v___y_3056_ = v_a_2999_;
v___y_3057_ = v_a_3000_;
v___y_3058_ = v_a_3001_;
v___y_3059_ = v_a_3002_;
v___y_3060_ = v_a_3003_;
v___y_3061_ = v_a_3004_;
goto v___jp_3053_;
}
else
{
lean_object* v___x_3072_; 
lean_inc(v___x_3052_);
v___x_3072_ = lean_array_push(v___x_3071_, v___x_3052_);
v_binders_3054_ = v___x_3072_;
v___y_3055_ = v_a_2998_;
v___y_3056_ = v_a_2999_;
v___y_3057_ = v_a_3000_;
v___y_3058_ = v_a_3001_;
v___y_3059_ = v_a_3002_;
v___y_3060_ = v_a_3003_;
v___y_3061_ = v_a_3004_;
goto v___jp_3053_;
}
v___jp_3007_:
{
lean_object* v___x_3016_; lean_object* v___x_3017_; uint8_t v___x_3018_; 
v___x_3016_ = lean_array_get_size(v_binders_3008_);
v___x_3017_ = lean_unsigned_to_nat(0u);
v___x_3018_ = lean_nat_dec_eq(v___x_3016_, v___x_3017_);
if (v___x_3018_ == 0)
{
lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3019_ = lean_unsigned_to_nat(1u);
v___x_3020_ = lean_nat_dec_eq(v___x_3016_, v___x_3019_);
if (v___x_3020_ == 0)
{
lean_object* v_ref_3021_; lean_object* v___y_3022_; uint8_t v___y_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; uint8_t v_tag_3036_; 
v_ref_3021_ = lean_ctor_get(v___y_3014_, 2);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___lam__0(v_ref_3021_, v___y_3009_, v___y_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_);
v___y_3022_ = _res.v0;
v___y_3023_ = _res.v1;
}
v___x_3024_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__1));
v___x_3025_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__2));
lean_inc_n(v___y_3022_, 3);
v___x_3026_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3026_, 0, v___y_3022_);
lean_ctor_set(v___x_3026_, 1, v___x_3025_);
v___x_3027_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_3028_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_3029_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__5));
v___x_3030_ = l_Lean_Syntax_SepArray_ofElems(v___x_3029_, v_binders_3008_);
lean_dec_ref(v_binders_3008_);
v___x_3031_ = l_Array_append___redArg(v___x_3028_, v___x_3030_);
lean_dec_ref(v___x_3030_);
v___x_3032_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3032_, 0, v___y_3022_);
lean_ctor_set(v___x_3032_, 1, v___x_3027_);
lean_ctor_set(v___x_3032_, 2, v___x_3031_);
v___x_3033_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___closed__3));
v___x_3034_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3034_, 0, v___y_3022_);
lean_ctor_set(v___x_3034_, 1, v___x_3033_);
v___x_3035_ = l_Lean_Syntax_node3(v___y_3022_, v___x_3024_, v___x_3026_, v___x_3032_, v___x_3034_);
v_tag_3036_ = 0;
struct lean_results_1 _res = {v___x_3035_, v_tag_3036_};
return _res;
}
else
{
lean_object* v___x_3037_; uint8_t v_tag_3038_; 
v___x_3037_ = lean_array_fget(v_binders_3008_, v___x_3017_);
lean_dec_ref(v_binders_3008_);
v_tag_3038_ = 0;
struct lean_results_1 _res = {v___x_3037_, v_tag_3038_};
return _res;
}
}
else
{
lean_object* v_ref_3039_; uint8_t v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; uint8_t v_tag_3046_; 
lean_dec_ref(v_binders_3008_);
v_ref_3039_ = lean_ctor_get(v___y_3014_, 2);
v___x_3040_ = 0;
v___x_3041_ = l_Lean_SourceInfo_fromRef(v_ref_3039_, v___x_3040_);
v___x_3042_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__10));
v___x_3043_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__15));
lean_inc(v___x_3041_);
v___x_3044_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3044_, 0, v___x_3041_);
lean_ctor_set(v___x_3044_, 1, v___x_3043_);
v___x_3045_ = l_Lean_Syntax_node1(v___x_3041_, v___x_3042_, v___x_3044_);
v_tag_3046_ = 0;
struct lean_results_1 _res = {v___x_3045_, v_tag_3046_};
return _res;
}
}
v___jp_3053_:
{
size_t v_sz_3062_; size_t v___x_3063_; lean_object* v___y_3064_; uint8_t v___y_3065_; 
v_sz_3062_ = lean_array_size(v_loopMutVars_2996_);
v___x_3063_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___redArg(v_loopMutVars_2996_, v_sz_3062_, v___x_3063_, v_binders_3054_);
v___y_3064_ = _res.v0;
v___y_3065_ = _res.v1;
}
if (v___y_3065_ == 0)
{
if (v_returnsEarly_2997_ == 0)
{
lean_dec(v___x_3052_);
v_binders_3008_ = v___y_3064_;
v___y_3009_ = v___y_3055_;
v___y_3010_ = v___y_3056_;
v___y_3011_ = v___y_3057_;
v___y_3012_ = v___y_3058_;
v___y_3013_ = v___y_3059_;
v___y_3014_ = v___y_3060_;
v___y_3015_ = v___y_3061_;
goto v___jp_3007_;
}
else
{
lean_object* v___x_3066_; lean_object* v___x_3067_; uint8_t v___x_3068_; 
v___x_3066_ = lean_array_get_size(v_loopMutVars_2996_);
v___x_3067_ = lean_unsigned_to_nat(0u);
v___x_3068_ = lean_nat_dec_eq(v___x_3066_, v___x_3067_);
if (v___x_3068_ == 0)
{
lean_dec(v___x_3052_);
v_binders_3008_ = v___y_3064_;
v___y_3009_ = v___y_3055_;
v___y_3010_ = v___y_3056_;
v___y_3011_ = v___y_3057_;
v___y_3012_ = v___y_3058_;
v___y_3013_ = v___y_3059_;
v___y_3014_ = v___y_3060_;
v___y_3015_ = v___y_3061_;
goto v___jp_3007_;
}
else
{
lean_object* v___x_3069_; 
v___x_3069_ = lean_array_push(v___y_3064_, v___x_3052_);
v_binders_3008_ = v___x_3069_;
v___y_3009_ = v___y_3055_;
v___y_3010_ = v___y_3056_;
v___y_3011_ = v___y_3057_;
v___y_3012_ = v___y_3058_;
v___y_3013_ = v___y_3059_;
v___y_3014_ = v___y_3060_;
v___y_3015_ = v___y_3061_;
goto v___jp_3007_;
}
}
}
else
{
uint8_t v_tag_3070_; 
lean_dec(v___x_3052_);
v_tag_3070_ = 1;
struct lean_results_1 _res = {v___y_3064_, v_tag_3070_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat___boxed(lean_object* v_loopMutVars_3073_, lean_object* v_returnsEarly_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_, lean_object* v_a_3082_){
_start:
{
uint8_t v_returnsEarly_boxed_3083_; lean_object* v_res_3084_; 
v_returnsEarly_boxed_3083_ = lean_unbox(v_returnsEarly_3074_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat(v_loopMutVars_3073_, v_returnsEarly_boxed_3083_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_, v_a_3081_);
v_res_3084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3084_, 0, _res.v0);
}
lean_dec(v_a_3081_);
lean_dec_ref(v_a_3080_);
lean_dec(v_a_3079_);
lean_dec_ref(v_a_3078_);
lean_dec(v_a_3077_);
lean_dec_ref(v_a_3076_);
lean_dec_ref(v_a_3075_);
lean_dec_ref(v_loopMutVars_3073_);
return v_res_3084_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0(lean_object* v_as_3085_, size_t v_sz_3086_, size_t v_i_3087_, lean_object* v_b_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___redArg(v_as_3085_, v_sz_3086_, v_i_3087_, v_b_3088_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0___boxed(lean_object* v_as_3099_, lean_object* v_sz_3100_, lean_object* v_i_3101_, lean_object* v_b_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_){
_start:
{
size_t v_sz_boxed_3111_; size_t v_i_boxed_3112_; lean_object* v_res_3113_; 
v_sz_boxed_3111_ = lean_unbox_usize(v_sz_3100_);
lean_dec(v_sz_3100_);
v_i_boxed_3112_ = lean_unbox_usize(v_i_3101_);
lean_dec(v_i_3101_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat_spec__0(v_as_3099_, v_sz_boxed_3111_, v_i_boxed_3112_, v_b_3102_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_, v___y_3108_, v___y_3109_);
v_res_3113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3113_, 0, _res.v0);
}
lean_dec(v___y_3109_);
lean_dec_ref(v___y_3108_);
lean_dec(v___y_3107_);
lean_dec_ref(v___y_3106_);
lean_dec(v___y_3105_);
lean_dec_ref(v___y_3104_);
lean_dec_ref(v___y_3103_);
lean_dec_ref(v_as_3099_);
return v_res_3113_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__14(void){
_start:
{
lean_object* v___x_3160_; lean_object* v___x_3161_; 
v___x_3160_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__13));
v___x_3161_ = l_String_toRawSubstring_x27(v___x_3160_);
return v___x_3161_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg(lean_object* v_as_3174_, size_t v_sz_3175_, size_t v_i_3176_, lean_object* v_b_3177_, lean_object* v___y_3178_){
_start:
{
uint8_t v___x_3180_; 
v___x_3180_ = lean_usize_dec_lt(v_i_3176_, v_sz_3175_);
if (v___x_3180_ == 0)
{
uint8_t v_tag_3181_; 
v_tag_3181_ = 0;
struct lean_results_1 _res = {v_b_3177_, v_tag_3181_};
return _res;
}
else
{
lean_object* v_toCold_3182_; lean_object* v_ref_3183_; lean_object* v_quotContext_3184_; lean_object* v_currMacroScope_3185_; lean_object* v_a_3186_; uint8_t v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v_ident_3204_; lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; lean_object* v___x_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3227_; size_t v___x_3228_; size_t v___x_3229_; 
v_toCold_3182_ = lean_ctor_get(v___y_3178_, 0);
v_ref_3183_ = lean_ctor_get(v___y_3178_, 2);
v_quotContext_3184_ = lean_ctor_get(v_toCold_3182_, 8);
v_currMacroScope_3185_ = lean_ctor_get(v_toCold_3182_, 9);
v_a_3186_ = lean_array_uget_borrowed(v_as_3174_, v_i_3176_);
v___x_3187_ = 0;
v___x_3188_ = l_Lean_SourceInfo_fromRef(v_ref_3183_, v___x_3187_);
v___x_3189_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__20));
v___x_3190_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__0));
lean_inc_n(v___x_3188_, 17);
v___x_3191_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3191_, 0, v___x_3188_);
lean_ctor_set(v___x_3191_, 1, v___x_3189_);
v___x_3192_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__1));
v___x_3193_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__3));
v___x_3194_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__4));
v___x_3195_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3195_, 0, v___x_3188_);
lean_ctor_set(v___x_3195_, 1, v___x_3194_);
v___x_3196_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__6));
v___x_3197_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__8));
v___x_3198_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__9));
v___x_3199_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3199_, 0, v___x_3188_);
lean_ctor_set(v___x_3199_, 1, v___x_3198_);
v___x_3200_ = l_Lean_Syntax_node1(v___x_3188_, v___x_3197_, v___x_3199_);
v___x_3201_ = l_Lean_Syntax_node1(v___x_3188_, v___x_3196_, v___x_3200_);
v___x_3202_ = l_Lean_Syntax_node2(v___x_3188_, v___x_3193_, v___x_3195_, v___x_3201_);
v___x_3203_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__10));
v_ident_3204_ = lean_ctor_get(v_a_3186_, 0);
v___x_3205_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_3206_ = l_Lean_Syntax_node1(v___x_3188_, v___x_3205_, v___x_3202_);
v___x_3207_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__11));
v___x_3208_ = l_Lean_Syntax_node1(v___x_3188_, v___x_3192_, v___x_3206_);
v___x_3209_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__12));
lean_inc_n(v_ident_3204_, 2);
v___x_3210_ = l_Lean_Syntax_node1(v___x_3188_, v___x_3209_, v_ident_3204_);
v___x_3211_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_3212_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3212_, 0, v___x_3188_);
lean_ctor_set(v___x_3212_, 1, v___x_3205_);
lean_ctor_set(v___x_3212_, 2, v___x_3211_);
v___x_3213_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__27));
v___x_3214_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3214_, 0, v___x_3188_);
lean_ctor_set(v___x_3214_, 1, v___x_3213_);
v___x_3215_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0));
v___x_3216_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__14, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__14_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__14);
v___x_3217_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__17));
lean_inc(v_currMacroScope_3185_);
lean_inc(v_quotContext_3184_);
v___x_3218_ = l_Lean_addMacroScope(v_quotContext_3184_, v___x_3217_, v_currMacroScope_3185_);
v___x_3219_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__19));
v___x_3220_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3220_, 0, v___x_3188_);
lean_ctor_set(v___x_3220_, 1, v___x_3216_);
lean_ctor_set(v___x_3220_, 2, v___x_3218_);
lean_ctor_set(v___x_3220_, 3, v___x_3219_);
v___x_3221_ = l_Lean_Syntax_node1(v___x_3188_, v___x_3205_, v_ident_3204_);
v___x_3222_ = l_Lean_Syntax_node2(v___x_3188_, v___x_3215_, v___x_3220_, v___x_3221_);
lean_inc_ref(v___x_3212_);
v___x_3223_ = l_Lean_Syntax_node5(v___x_3188_, v___x_3207_, v___x_3210_, v___x_3212_, v___x_3212_, v___x_3214_, v___x_3222_);
v___x_3224_ = l_Lean_Syntax_node1(v___x_3188_, v___x_3203_, v___x_3223_);
v___x_3225_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___closed__20));
v___x_3226_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3226_, 0, v___x_3188_);
lean_ctor_set(v___x_3226_, 1, v___x_3225_);
v___x_3227_ = l_Lean_Syntax_node5(v___x_3188_, v___x_3190_, v___x_3191_, v___x_3208_, v___x_3224_, v___x_3226_, v_b_3177_);
v___x_3228_ = ((size_t)1ULL);
v___x_3229_ = lean_usize_add(v_i_3176_, v___x_3228_);
v_i_3176_ = v___x_3229_;
v_b_3177_ = v___x_3227_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg___boxed(lean_object* v_as_3232_, lean_object* v_sz_3233_, lean_object* v_i_3234_, lean_object* v_b_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
size_t v_sz_boxed_3238_; size_t v_i_boxed_3239_; lean_object* v_res_3240_; 
v_sz_boxed_3238_ = lean_unbox_usize(v_sz_3233_);
lean_dec(v_sz_3233_);
v_i_boxed_3239_ = lean_unbox_usize(v_i_3234_);
lean_dec(v_i_3234_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg(v_as_3232_, v_sz_boxed_3238_, v_i_boxed_3239_, v_b_3235_, v___y_3236_);
v_res_3240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3240_, 0, _res.v0);
}
lean_dec_ref(v___y_3236_);
lean_dec_ref(v_as_3232_);
return v_res_3240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs(lean_object* v_g_3241_, lean_object* v_e_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_){
_start:
{
lean_object* v_erasedMutVars_3251_; size_t v_sz_3252_; size_t v___x_3253_; 
v_erasedMutVars_3251_ = lean_ctor_get(v_g_3241_, 5);
v_sz_3252_ = lean_array_size(v_erasedMutVars_3251_);
v___x_3253_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg(v_erasedMutVars_3251_, v_sz_3252_, v___x_3253_, v_e_3242_, v_a_3248_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs___boxed(lean_object* v_g_3256_, lean_object* v_e_3257_, lean_object* v_a_3258_, lean_object* v_a_3259_, lean_object* v_a_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_){
_start:
{
lean_object* v_res_3266_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs(v_g_3256_, v_e_3257_, v_a_3258_, v_a_3259_, v_a_3260_, v_a_3261_, v_a_3262_, v_a_3263_, v_a_3264_);
v_res_3266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3266_, 0, _res.v0);
}
lean_dec(v_a_3264_);
lean_dec_ref(v_a_3263_);
lean_dec(v_a_3262_);
lean_dec_ref(v_a_3261_);
lean_dec(v_a_3260_);
lean_dec_ref(v_a_3259_);
lean_dec_ref(v_a_3258_);
lean_dec_ref(v_g_3256_);
return v_res_3266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0(lean_object* v_as_3267_, size_t v_sz_3268_, size_t v_i_3269_, lean_object* v_b_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___redArg(v_as_3267_, v_sz_3268_, v_i_3269_, v_b_3270_, v___y_3276_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0___boxed(lean_object* v_as_3281_, lean_object* v_sz_3282_, lean_object* v_i_3283_, lean_object* v_b_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_){
_start:
{
size_t v_sz_boxed_3293_; size_t v_i_boxed_3294_; lean_object* v_res_3295_; 
v_sz_boxed_3293_ = lean_unbox_usize(v_sz_3282_);
lean_dec(v_sz_3282_);
v_i_boxed_3294_ = lean_unbox_usize(v_i_3283_);
lean_dec(v_i_3283_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs_spec__0(v_as_3281_, v_sz_boxed_3293_, v_i_boxed_3294_, v_b_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_, v___y_3290_, v___y_3291_);
v_res_3295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3295_, 0, _res.v0);
}
lean_dec(v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3289_);
lean_dec_ref(v___y_3288_);
lean_dec(v___y_3287_);
lean_dec_ref(v___y_3286_);
lean_dec_ref(v___y_3285_);
lean_dec_ref(v_as_3281_);
return v_res_3295_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkStateFun(lean_object* v_g_3296_, lean_object* v_e_3297_, lean_object* v_a_3298_, lean_object* v_a_3299_, lean_object* v_a_3300_, lean_object* v_a_3301_, lean_object* v_a_3302_, lean_object* v_a_3303_, lean_object* v_a_3304_){
_start:
{
lean_object* v___y_3306_; uint8_t v___y_3307_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs(v_g_3296_, v_e_3297_, v_a_3298_, v_a_3299_, v_a_3300_, v_a_3301_, v_a_3302_, v_a_3303_, v_a_3304_);
v___y_3306_ = _res.v0;
v___y_3307_ = _res.v1;
}
if (v___y_3307_ == 0)
{
lean_object* v_ref_3308_; lean_object* v_statePat_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; uint8_t v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; uint8_t v_tag_3324_; 
v_ref_3308_ = lean_ctor_get(v_a_3303_, 2);
v_statePat_3309_ = lean_ctor_get(v_g_3296_, 4);
lean_inc(v_statePat_3309_);
lean_dec_ref(v_g_3296_);
v___x_3310_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__0));
v___x_3311_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1));
v___x_3312_ = 0;
v___x_3313_ = l_Lean_SourceInfo_fromRef(v_ref_3308_, v___x_3312_);
lean_inc_n(v___x_3313_, 5);
v___x_3314_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3314_, 0, v___x_3313_);
lean_ctor_set(v___x_3314_, 1, v___x_3310_);
v___x_3315_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3));
v___x_3316_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_3317_ = l_Lean_Syntax_node1(v___x_3313_, v___x_3316_, v_statePat_3309_);
v___x_3318_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_3319_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3319_, 0, v___x_3313_);
lean_ctor_set(v___x_3319_, 1, v___x_3316_);
lean_ctor_set(v___x_3319_, 2, v___x_3318_);
v___x_3320_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_3321_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3321_, 0, v___x_3313_);
lean_ctor_set(v___x_3321_, 1, v___x_3320_);
v___x_3322_ = l_Lean_Syntax_node4(v___x_3313_, v___x_3315_, v___x_3317_, v___x_3319_, v___x_3321_, v___y_3306_);
v___x_3323_ = l_Lean_Syntax_node2(v___x_3313_, v___x_3311_, v___x_3314_, v___x_3322_);
v_tag_3324_ = 0;
struct lean_results_1 _res = {v___x_3323_, v_tag_3324_};
return _res;
}
else
{
lean_dec_ref(v_g_3296_);
struct lean_results_1 _res = {v___y_3306_, v___y_3307_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkStateFun___boxed(lean_object* v_g_3325_, lean_object* v_e_3326_, lean_object* v_a_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_, lean_object* v_a_3330_, lean_object* v_a_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_, lean_object* v_a_3334_){
_start:
{
lean_object* v_res_3335_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkStateFun(v_g_3325_, v_e_3326_, v_a_3327_, v_a_3328_, v_a_3329_, v_a_3330_, v_a_3331_, v_a_3332_, v_a_3333_);
v_res_3335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3335_, 0, _res.v0);
}
lean_dec(v_a_3333_);
lean_dec_ref(v_a_3332_);
lean_dec(v_a_3331_);
lean_dec_ref(v_a_3330_);
lean_dec(v_a_3329_);
lean_dec_ref(v_a_3328_);
lean_dec_ref(v_a_3327_);
return v_res_3335_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__7(void){
_start:
{
lean_object* v___x_3351_; lean_object* v___x_3352_; 
v___x_3351_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__6));
v___x_3352_ = l_String_toRawSubstring_x27(v___x_3351_);
return v___x_3352_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__12(void){
_start:
{
lean_object* v___x_3362_; lean_object* v___x_3363_; 
v___x_3362_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__11));
v___x_3363_ = l_String_toRawSubstring_x27(v___x_3362_);
return v___x_3363_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__18(void){
_start:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; 
v___x_3374_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__17));
v___x_3375_ = l_Lean_stringToMessageData(v___x_3374_);
return v___x_3375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall(lean_object* v_g_3376_, lean_object* v_ref_3377_, lean_object* v_gadget_3378_, lean_object* v_annotations_3379_, lean_object* v_a_3380_, lean_object* v_a_3381_, lean_object* v_a_3382_, lean_object* v_a_3383_, lean_object* v_a_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_){
_start:
{
lean_object* v___y_3389_; lean_object* v___y_3390_; lean_object* v___y_3391_; lean_object* v___y_3392_; lean_object* v___y_3393_; lean_object* v___y_3394_; lean_object* v___y_3395_; lean_object* v___x_3451_; lean_object* v_env_3452_; uint8_t v___x_3453_; uint8_t v___x_3454_; 
v___x_3451_ = lean_st_ref_get(v_a_3386_);
v_env_3452_ = lean_ctor_get(v___x_3451_, 0);
lean_inc_ref(v_env_3452_);
lean_dec(v___x_3451_);
v___x_3453_ = 1;
v___x_3454_ = l_Lean_Environment_contains(v_env_3452_, v_gadget_3378_, v___x_3453_);
lean_dec_ref(v_env_3452_);
if (v___x_3454_ == 0)
{
lean_object* v___x_3455_; lean_object* v___y_3456_; uint8_t v___y_3457_; uint8_t v_tag_3458_; 
lean_dec(v_gadget_3378_);
lean_dec_ref(v_g_3376_);
v___x_3455_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__18, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__18_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__18);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(v_ref_3377_, v___x_3455_, v_a_3380_, v_a_3381_, v_a_3382_, v_a_3383_, v_a_3384_, v_a_3385_, v_a_3386_);
v___y_3456_ = _res.v0;
v___y_3457_ = _res.v1;
}
v_tag_3458_ = 1;
struct lean_results_1 _res = {v___y_3456_, v_tag_3458_};
return _res;
}
else
{
v___y_3389_ = v_a_3380_;
v___y_3390_ = v_a_3381_;
v___y_3391_ = v_a_3382_;
v___y_3392_ = v_a_3383_;
v___y_3393_ = v_a_3384_;
v___y_3394_ = v_a_3385_;
v___y_3395_ = v_a_3386_;
goto v___jp_3388_;
}
v___jp_3388_:
{
lean_object* v_xs_3396_; lean_object* v_init_3397_; lean_object* v_body_3398_; lean_object* v_00_u03c3_3399_; lean_object* v___y_3400_; uint8_t v___y_3401_; 
v_xs_3396_ = lean_ctor_get(v_g_3376_, 0);
lean_inc_ref(v_xs_3396_);
v_init_3397_ = lean_ctor_get(v_g_3376_, 1);
lean_inc_ref(v_init_3397_);
v_body_3398_ = lean_ctor_get(v_g_3376_, 2);
lean_inc_ref(v_body_3398_);
v_00_u03c3_3399_ = lean_ctor_get(v_g_3376_, 3);
lean_inc_ref(v_00_u03c3_3399_);
lean_dec_ref(v_g_3376_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_xs_3396_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_);
v___y_3400_ = _res.v0;
v___y_3401_ = _res.v1;
}
if (v___y_3401_ == 0)
{
lean_object* v___y_3402_; uint8_t v___y_3403_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_init_3397_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_);
v___y_3402_ = _res.v0;
v___y_3403_ = _res.v1;
}
if (v___y_3403_ == 0)
{
lean_object* v___y_3404_; uint8_t v___y_3405_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_body_3398_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_);
v___y_3404_ = _res.v0;
v___y_3405_ = _res.v1;
}
if (v___y_3405_ == 0)
{
lean_object* v_toCold_3406_; lean_object* v_ref_3407_; lean_object* v_quotContext_3408_; lean_object* v_currMacroScope_3409_; uint8_t v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v_monadInfo_3436_; lean_object* v_m_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; uint8_t v___x_3444_; lean_object* v___x_3445_; 
v_toCold_3406_ = lean_ctor_get(v___y_3394_, 0);
v_ref_3407_ = lean_ctor_get(v___y_3394_, 2);
v_quotContext_3408_ = lean_ctor_get(v_toCold_3406_, 8);
v_currMacroScope_3409_ = lean_ctor_get(v_toCold_3406_, 9);
v___x_3410_ = 0;
v___x_3411_ = l_Lean_SourceInfo_fromRef(v_ref_3407_, v___x_3410_);
v___x_3412_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__0));
v___x_3413_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__1));
lean_inc_n(v___x_3411_, 9);
v___x_3414_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3414_, 0, v___x_3411_);
lean_ctor_set(v___x_3414_, 1, v___x_3412_);
v___x_3415_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__4));
v___x_3416_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__5));
v___x_3417_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3417_, 0, v___x_3411_);
lean_ctor_set(v___x_3417_, 1, v___x_3416_);
v___x_3418_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_3419_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__7, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__7_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__7);
v___x_3420_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__8));
lean_inc_n(v_currMacroScope_3409_, 2);
lean_inc_n(v_quotContext_3408_, 2);
v___x_3421_ = l_Lean_addMacroScope(v_quotContext_3408_, v___x_3420_, v_currMacroScope_3409_);
v___x_3422_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__10));
v___x_3423_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3423_, 0, v___x_3411_);
lean_ctor_set(v___x_3423_, 1, v___x_3419_);
lean_ctor_set(v___x_3423_, 2, v___x_3421_);
lean_ctor_set(v___x_3423_, 3, v___x_3422_);
v___x_3424_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__12, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__12_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__12);
v___x_3425_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__14));
v___x_3426_ = l_Lean_addMacroScope(v_quotContext_3408_, v___x_3425_, v_currMacroScope_3409_);
v___x_3427_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___closed__16));
v___x_3428_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3428_, 0, v___x_3411_);
lean_ctor_set(v___x_3428_, 1, v___x_3424_);
lean_ctor_set(v___x_3428_, 2, v___x_3426_);
lean_ctor_set(v___x_3428_, 3, v___x_3427_);
v___x_3429_ = l_Lean_Syntax_node2(v___x_3411_, v___x_3418_, v___x_3423_, v___x_3428_);
v___x_3430_ = l_Lean_Syntax_node2(v___x_3411_, v___x_3415_, v___x_3417_, v___x_3429_);
v___x_3431_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__5));
v___x_3432_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3432_, 0, v___x_3411_);
lean_ctor_set(v___x_3432_, 1, v___x_3431_);
v___x_3433_ = l_Array_mkArray3___redArg(v___y_3400_, v___y_3402_, v___y_3404_);
v___x_3434_ = l_Array_append___redArg(v___x_3433_, v_annotations_3379_);
v___x_3435_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3435_, 0, v___x_3411_);
lean_ctor_set(v___x_3435_, 1, v___x_3418_);
lean_ctor_set(v___x_3435_, 2, v___x_3434_);
v_monadInfo_3436_ = lean_ctor_get(v___y_3389_, 0);
v_m_3437_ = lean_ctor_get(v_monadInfo_3436_, 0);
v___x_3438_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg___closed__0));
v___x_3439_ = l_Lean_mkIdent(v_gadget_3378_);
v___x_3440_ = l_Lean_Syntax_node2(v___x_3411_, v___x_3438_, v___x_3439_, v___x_3435_);
v___x_3441_ = l_Lean_Syntax_node4(v___x_3411_, v___x_3413_, v___x_3414_, v___x_3430_, v___x_3432_, v___x_3440_);
lean_inc_ref(v_m_3437_);
v___x_3442_ = l_Lean_Expr_app___override(v_m_3437_, v_00_u03c3_3399_);
v___x_3443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3443_, 0, v___x_3442_);
v___x_3444_ = 1;
v___x_3445_ = lean_box(0);
return l_Lean_Elab_Term_elabTermEnsuringType(v___x_3441_, v___x_3443_, v___x_3444_, v___x_3444_, v___x_3445_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_);
}
else
{
uint8_t v_tag_3448_; 
lean_dec(v___y_3402_);
lean_dec(v___y_3400_);
lean_dec_ref(v_00_u03c3_3399_);
lean_dec(v_gadget_3378_);
v_tag_3448_ = 1;
struct lean_results_1 _res = {v___y_3404_, v_tag_3448_};
return _res;
}
}
else
{
uint8_t v_tag_3449_; 
lean_dec(v___y_3400_);
lean_dec_ref(v_00_u03c3_3399_);
lean_dec_ref(v_body_3398_);
lean_dec(v_gadget_3378_);
v_tag_3449_ = 1;
struct lean_results_1 _res = {v___y_3402_, v_tag_3449_};
return _res;
}
}
else
{
uint8_t v_tag_3450_; 
lean_dec_ref(v_00_u03c3_3399_);
lean_dec_ref(v_body_3398_);
lean_dec_ref(v_init_3397_);
lean_dec(v_gadget_3378_);
v_tag_3450_ = 1;
struct lean_results_1 _res = {v___y_3400_, v_tag_3450_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall___boxed(lean_object* v_g_3459_, lean_object* v_ref_3460_, lean_object* v_gadget_3461_, lean_object* v_annotations_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_, lean_object* v_a_3470_){
_start:
{
lean_object* v_res_3471_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall(v_g_3459_, v_ref_3460_, v_gadget_3461_, v_annotations_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_, v_a_3468_, v_a_3469_);
v_res_3471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3471_, 0, _res.v0);
}
lean_dec(v_a_3469_);
lean_dec_ref(v_a_3468_);
lean_dec(v_a_3467_);
lean_dec_ref(v_a_3466_);
lean_dec(v_a_3465_);
lean_dec_ref(v_a_3464_);
lean_dec_ref(v_a_3463_);
lean_dec_ref(v_annotations_3462_);
lean_dec(v_ref_3460_);
return v_res_3471_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; 
v___x_3472_ = lean_box(0);
v___x_3473_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_3474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3474_, 0, v___x_3473_);
lean_ctor_set(v___x_3474_, 1, v___x_3472_);
return v___x_3474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg(){
_start:
{
lean_object* v___x_3476_; uint8_t v_tag_3477_; 
v___x_3476_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg___closed__0);
v_tag_3477_ = 1;
struct lean_results_1 _res = {v___x_3476_, v_tag_3477_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg___boxed(lean_object* v___y_3478_){
_start:
{
lean_object* v_res_3479_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
v_res_3479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3479_, 0, _res.v0);
}
return v_res_3479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0(lean_object* v_00_u03b1_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___boxed(lean_object* v_00_u03b1_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_){
_start:
{
lean_object* v_res_3500_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0(v_00_u03b1_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_, v___y_3496_, v___y_3497_, v___y_3498_);
v_res_3500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3500_, 0, _res.v0);
}
lean_dec(v___y_3498_);
lean_dec_ref(v___y_3497_);
lean_dec(v___y_3496_);
lean_dec_ref(v___y_3495_);
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec_ref(v___y_3492_);
return v_res_3500_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__3(void){
_start:
{
lean_object* v___x_3508_; lean_object* v___x_3509_; 
v___x_3508_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__2));
v___x_3509_ = l_Lean_stringToMessageData(v___x_3508_);
return v___x_3509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant(lean_object* v_invClause_3510_, lean_object* v_a_3511_, lean_object* v_a_3512_, lean_object* v_a_3513_, lean_object* v_a_3514_, lean_object* v_a_3515_, lean_object* v_a_3516_, lean_object* v_a_3517_){
_start:
{
lean_object* v___y_3520_; lean_object* v___y_3521_; lean_object* v___y_3522_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3525_; lean_object* v___y_3526_; lean_object* v___x_3548_; uint8_t v___x_3549_; 
v___x_3548_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__19));
lean_inc(v_invClause_3510_);
v___x_3549_ = l_Lean_Syntax_isOfKind(v_invClause_3510_, v___x_3548_);
if (v___x_3549_ == 0)
{
v___y_3520_ = v_a_3511_;
v___y_3521_ = v_a_3512_;
v___y_3522_ = v_a_3513_;
v___y_3523_ = v_a_3514_;
v___y_3524_ = v_a_3515_;
v___y_3525_ = v_a_3516_;
v___y_3526_ = v_a_3517_;
goto v___jp_3519_;
}
else
{
lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; uint8_t v___x_3553_; 
v___x_3550_ = lean_unsigned_to_nat(1u);
v___x_3551_ = l_Lean_Syntax_getArg(v_invClause_3510_, v___x_3550_);
v___x_3552_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3));
lean_inc(v___x_3551_);
v___x_3553_ = l_Lean_Syntax_isOfKind(v___x_3551_, v___x_3552_);
if (v___x_3553_ == 0)
{
lean_dec(v___x_3551_);
v___y_3520_ = v_a_3511_;
v___y_3521_ = v_a_3512_;
v___y_3522_ = v_a_3513_;
v___y_3523_ = v_a_3514_;
v___y_3524_ = v_a_3515_;
v___y_3525_ = v_a_3516_;
v___y_3526_ = v_a_3517_;
goto v___jp_3519_;
}
else
{
lean_object* v___x_3554_; uint8_t v___x_3555_; 
v___x_3554_ = l_Lean_Syntax_getArg(v___x_3551_, v___x_3550_);
lean_dec(v___x_3551_);
lean_inc(v___x_3554_);
v___x_3555_ = l_Lean_Syntax_matchesNull(v___x_3554_, v___x_3550_);
if (v___x_3555_ == 0)
{
lean_dec(v___x_3554_);
v___y_3520_ = v_a_3511_;
v___y_3521_ = v_a_3512_;
v___y_3522_ = v_a_3513_;
v___y_3523_ = v_a_3514_;
v___y_3524_ = v_a_3515_;
v___y_3525_ = v_a_3516_;
v___y_3526_ = v_a_3517_;
goto v___jp_3519_;
}
else
{
lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; uint8_t v___x_3559_; 
v___x_3556_ = lean_unsigned_to_nat(0u);
v___x_3557_ = l_Lean_Syntax_getArg(v___x_3554_, v___x_3556_);
lean_dec(v___x_3554_);
v___x_3558_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__1));
lean_inc(v___x_3557_);
v___x_3559_ = l_Lean_Syntax_isOfKind(v___x_3557_, v___x_3558_);
if (v___x_3559_ == 0)
{
lean_dec(v___x_3557_);
v___y_3520_ = v_a_3511_;
v___y_3521_ = v_a_3512_;
v___y_3522_ = v_a_3513_;
v___y_3523_ = v_a_3514_;
v___y_3524_ = v_a_3515_;
v___y_3525_ = v_a_3516_;
v___y_3526_ = v_a_3517_;
goto v___jp_3519_;
}
else
{
lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___y_3562_; uint8_t v___y_3563_; uint8_t v_tag_3564_; 
lean_dec(v_invClause_3510_);
v___x_3560_ = l_Lean_Syntax_getArg(v___x_3557_, v___x_3550_);
lean_dec(v___x_3557_);
v___x_3561_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__3, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__3_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(v___x_3560_, v___x_3561_, v_a_3511_, v_a_3512_, v_a_3513_, v_a_3514_, v_a_3515_, v_a_3516_, v_a_3517_);
v___y_3562_ = _res.v0;
v___y_3563_ = _res.v1;
}
lean_dec(v___x_3560_);
v_tag_3564_ = 1;
struct lean_results_1 _res = {v___y_3562_, v_tag_3564_};
return _res;
}
}
}
}
v___jp_3519_:
{
lean_object* v___x_3527_; uint8_t v___x_3528_; 
v___x_3527_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__19));
lean_inc(v_invClause_3510_);
v___x_3528_ = l_Lean_Syntax_isOfKind(v_invClause_3510_, v___x_3527_);
if (v___x_3528_ == 0)
{
lean_dec(v_invClause_3510_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; uint8_t v___x_3534_; 
v___x_3531_ = lean_unsigned_to_nat(1u);
v___x_3532_ = l_Lean_Syntax_getArg(v_invClause_3510_, v___x_3531_);
lean_dec(v_invClause_3510_);
v___x_3533_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3));
lean_inc(v___x_3532_);
v___x_3534_ = l_Lean_Syntax_isOfKind(v___x_3532_, v___x_3533_);
if (v___x_3534_ == 0)
{
lean_dec(v___x_3532_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_3537_; lean_object* v___x_3538_; uint8_t v___x_3539_; 
v___x_3537_ = lean_unsigned_to_nat(0u);
v___x_3538_ = l_Lean_Syntax_getArg(v___x_3532_, v___x_3531_);
v___x_3539_ = l_Lean_Syntax_matchesNull(v___x_3538_, v___x_3537_);
if (v___x_3539_ == 0)
{
lean_dec(v___x_3532_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v_body_3544_; lean_object* v_binders_3545_; lean_object* v___x_3546_; uint8_t v_tag_3547_; 
v___x_3542_ = l_Lean_Syntax_getArg(v___x_3532_, v___x_3537_);
v___x_3543_ = lean_unsigned_to_nat(3u);
v_body_3544_ = l_Lean_Syntax_getArg(v___x_3532_, v___x_3543_);
lean_dec(v___x_3532_);
v_binders_3545_ = l_Lean_Syntax_getArgs(v___x_3542_);
lean_dec(v___x_3542_);
v___x_3546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3546_, 0, v_binders_3545_);
lean_ctor_set(v___x_3546_, 1, v_body_3544_);
v_tag_3547_ = 0;
struct lean_results_1 _res = {v___x_3546_, v_tag_3547_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant___boxed(lean_object* v_invClause_3565_, lean_object* v_a_3566_, lean_object* v_a_3567_, lean_object* v_a_3568_, lean_object* v_a_3569_, lean_object* v_a_3570_, lean_object* v_a_3571_, lean_object* v_a_3572_, lean_object* v_a_3573_){
_start:
{
lean_object* v_res_3574_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant(v_invClause_3565_, v_a_3566_, v_a_3567_, v_a_3568_, v_a_3569_, v_a_3570_, v_a_3571_, v_a_3572_);
v_res_3574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3574_, 0, _res.v0);
}
lean_dec(v_a_3572_);
lean_dec_ref(v_a_3571_);
lean_dec(v_a_3570_);
lean_dec_ref(v_a_3569_);
lean_dec(v_a_3568_);
lean_dec_ref(v_a_3567_);
lean_dec_ref(v_a_3566_);
return v_res_3574_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__7(void){
_start:
{
lean_object* v___x_3590_; lean_object* v___x_3591_; 
v___x_3590_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__6));
v___x_3591_ = l_Lean_stringToMessageData(v___x_3590_);
return v___x_3591_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant(lean_object* v_g_3592_, lean_object* v_invClause_3593_, lean_object* v_h_x3f_3594_, lean_object* v_00_u03b1_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_, lean_object* v_a_3600_, lean_object* v_a_3601_, lean_object* v_a_3602_){
_start:
{
lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3610_; lean_object* v___y_3611_; lean_object* v___y_3612_; lean_object* v___y_3613_; lean_object* v___y_3619_; uint8_t v___y_3620_; 
lean_inc(v_invClause_3593_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant(v_invClause_3593_, v_a_3596_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_);
v___y_3619_ = _res.v0;
v___y_3620_ = _res.v1;
}
if (v___y_3620_ == 0)
{
lean_object* v_fst_3621_; lean_object* v_snd_3622_; lean_object* v___x_3624_; uint8_t v_isShared_3625_; uint8_t v_isSharedCheck_3690_; 
v_fst_3621_ = lean_ctor_get(v___y_3619_, 0);
v_snd_3622_ = lean_ctor_get(v___y_3619_, 1);
v_isSharedCheck_3690_ = !lean_is_exclusive(v___y_3619_);
if (v_isSharedCheck_3690_ == 0)
{
v___x_3624_ = v___y_3619_;
v_isShared_3625_ = v_isSharedCheck_3690_;
goto v_resetjp_3623_;
}
else
{
lean_inc(v_snd_3622_);
lean_inc(v_fst_3621_);
lean_dec(v___y_3619_);
v___x_3624_ = lean_box(0);
v_isShared_3625_ = v_isSharedCheck_3690_;
goto v_resetjp_3623_;
}
v_resetjp_3623_:
{
lean_object* v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3629_; lean_object* v___y_3630_; lean_object* v___y_3631_; lean_object* v___y_3632_; lean_object* v___y_3633_; lean_object* v___y_3674_; 
if (!lean_is_scalar(v_h_x3f_3594_))
{
lean_object* v_val_3688_; lean_object* v___x_3689_; 
v_val_3688_ = lean_ctor_get(v_h_x3f_3594_, 0);
lean_inc(v_val_3688_);
v___x_3689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3689_, 0, v_val_3688_);
v___y_3674_ = v___x_3689_;
goto v___jp_3673_;
}
else
{
lean_object* v___x_3687_; 
v___x_3687_ = lean_box(0);
v___y_3674_ = v___x_3687_;
goto v___jp_3673_;
}
v___jp_3626_:
{
lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___y_3639_; uint8_t v___y_3640_; 
v___x_3634_ = lean_unsigned_to_nat(2u);
v___x_3635_ = lean_unsigned_to_nat(0u);
v___x_3636_ = l_Array_extract___redArg(v_fst_3621_, v___x_3635_, v___x_3634_);
v___x_3637_ = lean_array_get_size(v_fst_3621_);
v___x_3638_ = l_Array_extract___redArg(v_fst_3621_, v___x_3634_, v___x_3637_);
lean_dec(v_fst_3621_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f(v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
v___y_3639_ = _res.v0;
v___y_3640_ = _res.v1;
}
if (v___y_3640_ == 0)
{
lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___y_3643_; uint8_t v___y_3644_; 
v___x_3641_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__0));
v___x_3642_ = lean_array_get_size(v___x_3638_);
lean_inc(v___y_3639_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders(v_invClause_3593_, v___x_3641_, v___x_3642_, v___y_3639_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
v___y_3643_ = _res.v0;
v___y_3644_ = _res.v1;
}
if (v___y_3644_ == 0)
{
lean_object* v___y_3645_; uint8_t v___y_3646_; 
lean_dec(v___y_3643_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun(v___x_3638_, v_snd_3622_, v___y_3639_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
v___y_3645_ = _res.v0;
v___y_3646_ = _res.v1;
}
lean_dec(v___y_3639_);
lean_dec_ref(v___x_3638_);
if (v___y_3646_ == 0)
{
lean_object* v___y_3647_; uint8_t v___y_3648_; 
lean_inc_ref(v_g_3592_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkStateFun(v_g_3592_, v___y_3645_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_);
v___y_3647_ = _res.v0;
v___y_3648_ = _res.v1;
}
if (v___y_3648_ == 0)
{
lean_object* v_ref_3649_; uint8_t v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3655_; 
v_ref_3649_ = lean_ctor_get(v___y_3632_, 2);
v___x_3650_ = 0;
v___x_3651_ = l_Lean_SourceInfo_fromRef(v_ref_3649_, v___x_3650_);
v___x_3652_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__0));
v___x_3653_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__1));
lean_inc(v___x_3651_);
if (v_isShared_3625_ == 0)
{
lean_ctor_set_tag(v___x_3624_, 2);
lean_ctor_set(v___x_3624_, 1, v___x_3652_);
lean_ctor_set(v___x_3624_, 0, v___x_3651_);
v___x_3655_ = v___x_3624_;
goto v_reusejp_3654_;
}
else
{
lean_object* v_reuseFailAlloc_3668_; 
v_reuseFailAlloc_3668_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3668_, 0, v___x_3651_);
lean_ctor_set(v_reuseFailAlloc_3668_, 1, v___x_3652_);
v___x_3655_ = v_reuseFailAlloc_3668_;
goto v_reusejp_3654_;
}
v_reusejp_3654_:
{
lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; 
v___x_3656_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3));
v___x_3657_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_3658_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_3659_ = l_Array_append___redArg(v___x_3658_, v___x_3636_);
lean_dec_ref(v___x_3636_);
lean_inc_n(v___x_3651_, 4);
v___x_3660_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3660_, 0, v___x_3651_);
lean_ctor_set(v___x_3660_, 1, v___x_3657_);
lean_ctor_set(v___x_3660_, 2, v___x_3659_);
v___x_3661_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3661_, 0, v___x_3651_);
lean_ctor_set(v___x_3661_, 1, v___x_3657_);
lean_ctor_set(v___x_3661_, 2, v___x_3658_);
v___x_3662_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_3663_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3663_, 0, v___x_3651_);
lean_ctor_set(v___x_3663_, 1, v___x_3662_);
v___x_3664_ = l_Lean_Syntax_node4(v___x_3651_, v___x_3656_, v___x_3660_, v___x_3661_, v___x_3663_, v___y_3647_);
v___x_3665_ = l_Lean_Syntax_node2(v___x_3651_, v___x_3653_, v___x_3655_, v___x_3664_);
if (!lean_is_scalar(v_h_x3f_3594_))
{
lean_object* v___x_3667_; 
v___x_3667_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__5));
v___y_3605_ = v___y_3632_;
v___y_3606_ = v___y_3630_;
v___y_3607_ = v___y_3629_;
v___y_3608_ = v___y_3633_;
v___y_3609_ = v___x_3665_;
v___y_3610_ = v___y_3631_;
v___y_3611_ = v___y_3628_;
v___y_3612_ = v___y_3627_;
v___y_3613_ = v___x_3667_;
goto v___jp_3604_;
}
else
{
lean_object* v___x_3666_; 
v___x_3666_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__3));
v___y_3605_ = v___y_3632_;
v___y_3606_ = v___y_3630_;
v___y_3607_ = v___y_3629_;
v___y_3608_ = v___y_3633_;
v___y_3609_ = v___x_3665_;
v___y_3610_ = v___y_3631_;
v___y_3611_ = v___y_3628_;
v___y_3612_ = v___y_3627_;
v___y_3613_ = v___x_3666_;
goto v___jp_3604_;
}
}
}
else
{
uint8_t v_tag_3669_; 
lean_dec_ref(v___x_3636_);
lean_del_object(v___x_3624_);
lean_dec(v_invClause_3593_);
lean_dec_ref(v_g_3592_);
v_tag_3669_ = 1;
struct lean_results_1 _res = {v___y_3647_, v_tag_3669_};
return _res;
}
}
else
{
uint8_t v_tag_3670_; 
lean_dec_ref(v___x_3636_);
lean_del_object(v___x_3624_);
lean_dec(v_invClause_3593_);
lean_dec_ref(v_g_3592_);
v_tag_3670_ = 1;
struct lean_results_1 _res = {v___y_3645_, v_tag_3670_};
return _res;
}
}
else
{
uint8_t v_tag_3671_; 
lean_dec(v___y_3639_);
lean_dec_ref(v___x_3638_);
lean_dec_ref(v___x_3636_);
lean_del_object(v___x_3624_);
lean_dec(v_snd_3622_);
lean_dec(v_invClause_3593_);
lean_dec_ref(v_g_3592_);
v_tag_3671_ = 1;
struct lean_results_1 _res = {v___y_3643_, v_tag_3671_};
return _res;
}
}
else
{
uint8_t v_tag_3672_; 
lean_dec_ref(v___x_3638_);
lean_dec_ref(v___x_3636_);
lean_del_object(v___x_3624_);
lean_dec(v_snd_3622_);
lean_dec(v_invClause_3593_);
lean_dec_ref(v_g_3592_);
v_tag_3672_ = 1;
struct lean_results_1 _res = {v___y_3639_, v_tag_3672_};
return _res;
}
}
v___jp_3673_:
{
lean_object* v_xs_3675_; lean_object* v_monadInfo_3676_; lean_object* v___y_3677_; uint8_t v___y_3678_; 
v_xs_3675_ = lean_ctor_get(v_g_3592_, 0);
v_monadInfo_3676_ = lean_ctor_get(v_a_3596_, 0);
lean_inc_ref(v_monadInfo_3676_);
lean_inc_ref(v_xs_3675_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkPureForIn___redArg(v_invClause_3593_, v___y_3674_, v_xs_3675_, v_00_u03b1_3595_, v_monadInfo_3676_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_);
v___y_3677_ = _res.v0;
v___y_3678_ = _res.v1;
}
lean_dec(v___y_3674_);
if (v___y_3678_ == 0)
{
lean_object* v___x_3679_; lean_object* v___x_3680_; uint8_t v___x_3681_; 
lean_dec(v___y_3677_);
v___x_3679_ = lean_unsigned_to_nat(2u);
v___x_3680_ = lean_array_get_size(v_fst_3621_);
v___x_3681_ = lean_nat_dec_le(v___x_3679_, v___x_3680_);
if (v___x_3681_ == 0)
{
lean_object* v___x_3682_; lean_object* v___y_3683_; uint8_t v___y_3684_; uint8_t v_tag_3685_; 
lean_del_object(v___x_3624_);
lean_dec(v_snd_3622_);
lean_dec(v_fst_3621_);
lean_dec_ref(v_g_3592_);
v___x_3682_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__7, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__7_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(v_invClause_3593_, v___x_3682_, v_a_3596_, v_a_3597_, v_a_3598_, v_a_3599_, v_a_3600_, v_a_3601_, v_a_3602_);
v___y_3683_ = _res.v0;
v___y_3684_ = _res.v1;
}
lean_dec(v_invClause_3593_);
v_tag_3685_ = 1;
struct lean_results_1 _res = {v___y_3683_, v_tag_3685_};
return _res;
}
else
{
v___y_3627_ = v_a_3596_;
v___y_3628_ = v_a_3597_;
v___y_3629_ = v_a_3598_;
v___y_3630_ = v_a_3599_;
v___y_3631_ = v_a_3600_;
v___y_3632_ = v_a_3601_;
v___y_3633_ = v_a_3602_;
goto v___jp_3626_;
}
}
else
{
uint8_t v_tag_3686_; 
lean_del_object(v___x_3624_);
lean_dec(v_snd_3622_);
lean_dec(v_fst_3621_);
lean_dec(v_invClause_3593_);
lean_dec_ref(v_g_3592_);
v_tag_3686_ = 1;
struct lean_results_1 _res = {v___y_3677_, v_tag_3686_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3691_; 
lean_dec_ref(v_00_u03b1_3595_);
lean_dec(v_invClause_3593_);
lean_dec_ref(v_g_3592_);
v_tag_3691_ = 1;
struct lean_results_1 _res = {v___y_3619_, v_tag_3691_};
return _res;
}
v___jp_3604_:
{
lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___y_3617_; uint8_t v___y_3618_; 
v___x_3614_ = lean_unsigned_to_nat(1u);
v___x_3615_ = lean_mk_empty_array_with_capacity(v___x_3614_);
v___x_3616_ = lean_array_push(v___x_3615_, v___y_3609_);
lean_inc(v___y_3613_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall(v_g_3592_, v_invClause_3593_, v___y_3613_, v___x_3616_, v___y_3612_, v___y_3611_, v___y_3607_, v___y_3606_, v___y_3610_, v___y_3605_, v___y_3608_);
v___y_3617_ = _res.v0;
v___y_3618_ = _res.v1;
}
lean_dec_ref(v___x_3616_);
lean_dec(v_invClause_3593_);
struct lean_results_1 _res = {v___y_3617_, v___y_3618_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___boxed(lean_object* v_g_3692_, lean_object* v_invClause_3693_, lean_object* v_h_x3f_3694_, lean_object* v_00_u03b1_3695_, lean_object* v_a_3696_, lean_object* v_a_3697_, lean_object* v_a_3698_, lean_object* v_a_3699_, lean_object* v_a_3700_, lean_object* v_a_3701_, lean_object* v_a_3702_, lean_object* v_a_3703_){
_start:
{
lean_object* v_res_3704_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant(v_g_3692_, v_invClause_3693_, v_h_x3f_3694_, v_00_u03b1_3695_, v_a_3696_, v_a_3697_, v_a_3698_, v_a_3699_, v_a_3700_, v_a_3701_, v_a_3702_);
v_res_3704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3704_, 0, _res.v0);
}
lean_dec(v_a_3702_);
lean_dec_ref(v_a_3701_);
lean_dec(v_a_3700_);
lean_dec_ref(v_a_3699_);
lean_dec(v_a_3698_);
lean_dec_ref(v_a_3697_);
lean_dec_ref(v_a_3696_);
lean_dec(v_h_x3f_3694_);
return v_res_3704_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0(lean_object* v_val_3706_, lean_object* v_a_3707_, lean_object* v_g_3708_, lean_object* v_____x_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_, lean_object* v___y_3715_, lean_object* v___y_3716_){
_start:
{
lean_object* v_fst_3718_; lean_object* v_snd_3719_; lean_object* v___x_3721_; uint8_t v_isShared_3722_; uint8_t v_isSharedCheck_3738_; 
v_fst_3718_ = lean_ctor_get(v_____x_3709_, 0);
v_snd_3719_ = lean_ctor_get(v_____x_3709_, 1);
v_isSharedCheck_3738_ = !lean_is_exclusive(v_____x_3709_);
if (v_isSharedCheck_3738_ == 0)
{
v___x_3721_ = v_____x_3709_;
v_isShared_3722_ = v_isSharedCheck_3738_;
goto v_resetjp_3720_;
}
else
{
lean_inc(v_snd_3719_);
lean_inc(v_fst_3718_);
lean_dec(v_____x_3709_);
v___x_3721_ = lean_box(0);
v_isShared_3722_ = v_isSharedCheck_3738_;
goto v_resetjp_3720_;
}
v_resetjp_3720_:
{
lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___y_3725_; uint8_t v___y_3726_; 
v___x_3723_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0___closed__0));
v___x_3724_ = lean_array_get_size(v_fst_3718_);
lean_inc(v_a_3707_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders(v_val_3706_, v___x_3723_, v___x_3724_, v_a_3707_, v___y_3710_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_, v___y_3715_, v___y_3716_);
v___y_3725_ = _res.v0;
v___y_3726_ = _res.v1;
}
if (v___y_3726_ == 0)
{
lean_object* v___y_3727_; uint8_t v___y_3728_; 
lean_dec(v___y_3725_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun(v_fst_3718_, v_snd_3719_, v_a_3707_, v___y_3710_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_, v___y_3715_, v___y_3716_);
v___y_3727_ = _res.v0;
v___y_3728_ = _res.v1;
}
lean_dec(v_a_3707_);
lean_dec(v_fst_3718_);
if (v___y_3728_ == 0)
{
lean_object* v___y_3729_; uint8_t v___y_3730_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkStateFun(v_g_3708_, v___y_3727_, v___y_3710_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_, v___y_3715_, v___y_3716_);
v___y_3729_ = _res.v0;
v___y_3730_ = _res.v1;
}
if (v___y_3730_ == 0)
{
lean_object* v___x_3732_; 
if (v_isShared_3722_ == 0)
{
lean_ctor_set(v___x_3721_, 1, v___y_3729_);
lean_ctor_set(v___x_3721_, 0, v_val_3706_);
v___x_3732_ = v___x_3721_;
goto v_reusejp_3731_;
}
else
{
lean_object* v_reuseFailAlloc_3734_; 
v_reuseFailAlloc_3734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3734_, 0, v_val_3706_);
lean_ctor_set(v_reuseFailAlloc_3734_, 1, v___y_3729_);
v___x_3732_ = v_reuseFailAlloc_3734_;
goto v_reusejp_3731_;
}
v_reusejp_3731_:
{
uint8_t v_tag_3733_; 
v_tag_3733_ = 0;
struct lean_results_1 _res = {v___x_3732_, v_tag_3733_};
return _res;
}
}
else
{
uint8_t v_tag_3735_; 
lean_del_object(v___x_3721_);
lean_dec(v_val_3706_);
v_tag_3735_ = 1;
struct lean_results_1 _res = {v___y_3729_, v_tag_3735_};
return _res;
}
}
else
{
uint8_t v_tag_3736_; 
lean_del_object(v___x_3721_);
lean_dec_ref(v_g_3708_);
lean_dec(v_val_3706_);
v_tag_3736_ = 1;
struct lean_results_1 _res = {v___y_3727_, v_tag_3736_};
return _res;
}
}
else
{
uint8_t v_tag_3737_; 
lean_del_object(v___x_3721_);
lean_dec(v_snd_3719_);
lean_dec(v_fst_3718_);
lean_dec_ref(v_g_3708_);
lean_dec(v_a_3707_);
lean_dec(v_val_3706_);
v_tag_3737_ = 1;
struct lean_results_1 _res = {v___y_3725_, v_tag_3737_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0___boxed(lean_object* v_val_3739_, lean_object* v_a_3740_, lean_object* v_g_3741_, lean_object* v_____x_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_){
_start:
{
lean_object* v_res_3751_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0(v_val_3739_, v_a_3740_, v_g_3741_, v_____x_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_);
v_res_3751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3751_, 0, _res.v0);
}
lean_dec(v___y_3749_);
lean_dec_ref(v___y_3748_);
lean_dec(v___y_3747_);
lean_dec_ref(v___y_3746_);
lean_dec(v___y_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
return v_res_3751_;
}
}
static lean_object* _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; 
v___x_3759_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__2));
v___x_3760_ = l_Lean_mkIdent(v___x_3759_);
return v___x_3760_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1(lean_object* v_g_3761_, lean_object* v___x_3762_, lean_object* v___x_3763_, lean_object* v___x_3764_, uint8_t v___x_3765_, lean_object* v___x_3766_, lean_object* v_val_3767_, lean_object* v_invBody_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_, lean_object* v___y_3772_, lean_object* v___y_3773_, lean_object* v___y_3774_, lean_object* v___y_3775_){
_start:
{
lean_object* v___y_3777_; uint8_t v___y_3778_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_wrapErasedProjs(v_g_3761_, v_invBody_3768_, v___y_3769_, v___y_3770_, v___y_3771_, v___y_3772_, v___y_3773_, v___y_3774_, v___y_3775_);
v___y_3777_ = _res.v0;
v___y_3778_ = _res.v1;
}
if (v___y_3778_ == 0)
{
lean_object* v_ref_3779_; lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v_statePat_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; uint8_t v_tag_3801_; 
v_ref_3779_ = lean_ctor_get(v___y_3774_, 2);
v___x_3780_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__0));
lean_inc_ref_n(v___x_3764_, 2);
lean_inc_ref_n(v___x_3763_, 2);
lean_inc_ref_n(v___x_3762_, 2);
v___x_3781_ = l_Lean_Name_mkStr4(v___x_3762_, v___x_3763_, v___x_3764_, v___x_3780_);
v_statePat_3782_ = lean_ctor_get(v_g_3761_, 4);
lean_inc(v_statePat_3782_);
lean_dec_ref(v_g_3761_);
v___x_3783_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__0));
v___x_3784_ = l_Lean_Name_mkStr4(v___x_3762_, v___x_3763_, v___x_3764_, v___x_3783_);
v___x_3785_ = l_Lean_SourceInfo_fromRef(v_ref_3779_, v___x_3765_);
v___x_3786_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__3, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__3_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___closed__3);
v___x_3787_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
lean_inc_n(v___x_3785_, 7);
v___x_3788_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3788_, 0, v___x_3785_);
lean_ctor_set(v___x_3788_, 1, v___x_3783_);
v___x_3789_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__2));
v___x_3790_ = l_Lean_Name_mkStr4(v___x_3762_, v___x_3763_, v___x_3764_, v___x_3789_);
v___x_3791_ = l_Lean_Syntax_node2(v___x_3785_, v___x_3787_, v___x_3766_, v_statePat_3782_);
v___x_3792_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
v___x_3793_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3785_);
lean_ctor_set(v___x_3793_, 1, v___x_3787_);
lean_ctor_set(v___x_3793_, 2, v___x_3792_);
v___x_3794_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_3795_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3795_, 0, v___x_3785_);
lean_ctor_set(v___x_3795_, 1, v___x_3794_);
v___x_3796_ = l_Lean_Syntax_node4(v___x_3785_, v___x_3790_, v___x_3791_, v___x_3793_, v___x_3795_, v___y_3777_);
v___x_3797_ = l_Lean_Syntax_node2(v___x_3785_, v___x_3784_, v___x_3788_, v___x_3796_);
v___x_3798_ = l_Lean_Syntax_node1(v___x_3785_, v___x_3787_, v___x_3797_);
v___x_3799_ = l_Lean_Syntax_node2(v___x_3785_, v___x_3781_, v___x_3786_, v___x_3798_);
v___x_3800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3800_, 0, v_val_3767_);
lean_ctor_set(v___x_3800_, 1, v___x_3799_);
v_tag_3801_ = 0;
struct lean_results_1 _res = {v___x_3800_, v_tag_3801_};
return _res;
}
else
{
uint8_t v_tag_3802_; 
lean_dec(v_val_3767_);
lean_dec(v___x_3766_);
lean_dec_ref(v___x_3764_);
lean_dec_ref(v___x_3763_);
lean_dec_ref(v___x_3762_);
lean_dec_ref(v_g_3761_);
v_tag_3802_ = 1;
struct lean_results_1 _res = {v___y_3777_, v_tag_3802_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1___boxed(lean_object* v_g_3803_, lean_object* v___x_3804_, lean_object* v___x_3805_, lean_object* v___x_3806_, lean_object* v___x_3807_, lean_object* v___x_3808_, lean_object* v_val_3809_, lean_object* v_invBody_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_){
_start:
{
uint8_t v___x_13677__boxed_3819_; lean_object* v_res_3820_; 
v___x_13677__boxed_3819_ = lean_unbox(v___x_3807_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1(v_g_3803_, v___x_3804_, v___x_3805_, v___x_3806_, v___x_13677__boxed_3819_, v___x_3808_, v_val_3809_, v_invBody_3810_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_);
v_res_3820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3820_, 0, _res.v0);
}
lean_dec(v___y_3817_);
lean_dec_ref(v___y_3816_);
lean_dec(v___y_3815_);
lean_dec_ref(v___y_3814_);
lean_dec(v___y_3813_);
lean_dec_ref(v___y_3812_);
lean_dec_ref(v___y_3811_);
return v_res_3820_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget(lean_object* v_g_3847_, lean_object* v_inv_x3f_3848_, lean_object* v_dec_x3f_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_, lean_object* v_a_3852_, lean_object* v_a_3853_, lean_object* v_a_3854_, lean_object* v_a_3855_, lean_object* v_a_3856_){
_start:
{
lean_object* v_fst_3859_; lean_object* v_fst_3860_; lean_object* v_snd_3861_; lean_object* v___y_3868_; lean_object* v_a_3869_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3908_; uint8_t v___y_3909_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f(v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___y_3908_ = _res.v0;
v___y_3909_ = _res.v1;
}
if (v___y_3909_ == 0)
{
lean_object* v_a_3911_; lean_object* v___y_3939_; 
if (!lean_is_scalar(v_inv_x3f_3848_))
{
lean_object* v_val_3951_; lean_object* v___y_3952_; uint8_t v___y_3953_; 
v_val_3951_ = lean_ctor_get(v_inv_x3f_3848_, 0);
lean_inc_n(v_val_3951_, 2);
lean_dec_ref_known(v_inv_x3f_3848_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant(v_val_3951_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___y_3952_ = _res.v0;
v___y_3953_ = _res.v1;
}
if (v___y_3953_ == 0)
{
lean_object* v_fst_3954_; lean_object* v_snd_3955_; lean_object* v___x_3957_; uint8_t v_isShared_3958_; uint8_t v_isSharedCheck_4013_; 
v_fst_3954_ = lean_ctor_get(v___y_3952_, 0);
v_snd_3955_ = lean_ctor_get(v___y_3952_, 1);
v_isSharedCheck_4013_ = !lean_is_exclusive(v___y_3952_);
if (v_isSharedCheck_4013_ == 0)
{
v___x_3957_ = v___y_3952_;
v_isShared_3958_ = v_isSharedCheck_4013_;
goto v_resetjp_3956_;
}
else
{
lean_inc(v_snd_3955_);
lean_inc(v_fst_3954_);
lean_dec(v___y_3952_);
v___x_3957_ = lean_box(0);
v_isShared_3958_ = v_isSharedCheck_4013_;
goto v_resetjp_3956_;
}
v_resetjp_3956_:
{
lean_object* v___x_3959_; lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___y_3970_; uint8_t v___y_3971_; 
v___x_3959_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__0));
v___x_3960_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__1));
v___x_3961_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__2));
v___x_3962_ = lean_box(0);
v___x_3963_ = lean_unsigned_to_nat(0u);
v___x_3964_ = lean_array_get(v___x_3962_, v_fst_3954_, v___x_3963_);
v___x_3965_ = lean_unsigned_to_nat(1u);
v___x_3966_ = lean_array_get_size(v_fst_3954_);
v___x_3967_ = l_Array_extract___redArg(v_fst_3954_, v___x_3965_, v___x_3966_);
lean_dec(v_fst_3954_);
v___x_3968_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant___closed__0));
v___x_3969_ = lean_array_get_size(v___x_3967_);
lean_inc(v___y_3908_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders(v_val_3951_, v___x_3968_, v___x_3969_, v___y_3908_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___y_3970_ = _res.v0;
v___y_3971_ = _res.v1;
}
if (v___y_3971_ == 0)
{
lean_object* v___y_3972_; uint8_t v___y_3973_; 
lean_dec(v___y_3970_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun(v___x_3967_, v_snd_3955_, v___y_3908_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___y_3972_ = _res.v0;
v___y_3973_ = _res.v1;
}
lean_dec_ref(v___x_3967_);
if (v___y_3973_ == 0)
{
lean_object* v___x_3974_; lean_object* v___y_3975_; uint8_t v___y_3976_; 
v___x_3974_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__7));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_3974_, v_a_3855_, v_a_3856_);
v___y_3975_ = _res.v0;
v___y_3976_ = _res.v1;
}
if (v___y_3976_ == 0)
{
uint8_t v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; uint8_t v___x_3980_; 
v___x_3977_ = 0;
v___x_3978_ = l_Lean_mkIdentFrom(v_val_3951_, v___y_3975_, v___x_3977_);
v___x_3979_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__10));
lean_inc(v___x_3964_);
v___x_3980_ = l_Lean_Syntax_isOfKind(v___x_3964_, v___x_3979_);
if (v___x_3980_ == 0)
{
lean_object* v_ref_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3986_; 
v_ref_3981_ = lean_ctor_get(v_a_3855_, 2);
v___x_3982_ = l_Lean_SourceInfo_fromRef(v_ref_3981_, v___x_3980_);
v___x_3983_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__30));
v___x_3984_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__8));
lean_inc(v___x_3982_);
if (v_isShared_3958_ == 0)
{
lean_ctor_set_tag(v___x_3957_, 2);
lean_ctor_set(v___x_3957_, 1, v___x_3983_);
lean_ctor_set(v___x_3957_, 0, v___x_3982_);
v___x_3986_ = v___x_3957_;
goto v_reusejp_3985_;
}
else
{
lean_object* v_reuseFailAlloc_4008_; 
v_reuseFailAlloc_4008_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4008_, 0, v___x_3982_);
lean_ctor_set(v_reuseFailAlloc_4008_, 1, v___x_3983_);
v___x_3986_ = v_reuseFailAlloc_4008_;
goto v_reusejp_3985_;
}
v_reusejp_3985_:
{
lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; 
v___x_3987_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__13));
v___x_3988_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__23);
lean_inc_n(v___x_3982_, 11);
v___x_3989_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3989_, 0, v___x_3982_);
lean_ctor_set(v___x_3989_, 1, v___x_3987_);
lean_ctor_set(v___x_3989_, 2, v___x_3988_);
v___x_3990_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__12));
lean_inc(v___x_3978_);
lean_inc_ref_n(v___x_3989_, 2);
v___x_3991_ = l_Lean_Syntax_node2(v___x_3982_, v___x_3990_, v___x_3989_, v___x_3978_);
v___x_3992_ = l_Lean_Syntax_node1(v___x_3982_, v___x_3987_, v___x_3991_);
v___x_3993_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__39));
v___x_3994_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3994_, 0, v___x_3982_);
lean_ctor_set(v___x_3994_, 1, v___x_3993_);
v___x_3995_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__13));
v___x_3996_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__14));
v___x_3997_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__42));
v___x_3998_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3982_);
lean_ctor_set(v___x_3998_, 1, v___x_3997_);
v___x_3999_ = l_Lean_Syntax_node1(v___x_3982_, v___x_3987_, v___x_3964_);
v___x_4000_ = l_Lean_Syntax_node1(v___x_3982_, v___x_3987_, v___x_3999_);
v___x_4001_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__50));
v___x_4002_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4002_, 0, v___x_3982_);
lean_ctor_set(v___x_4002_, 1, v___x_4001_);
v___x_4003_ = l_Lean_Syntax_node4(v___x_3982_, v___x_3996_, v___x_3998_, v___x_4000_, v___x_4002_, v___y_3972_);
v___x_4004_ = l_Lean_Syntax_node1(v___x_3982_, v___x_3987_, v___x_4003_);
v___x_4005_ = l_Lean_Syntax_node1(v___x_3982_, v___x_3995_, v___x_4004_);
v___x_4006_ = l_Lean_Syntax_node6(v___x_3982_, v___x_3984_, v___x_3986_, v___x_3989_, v___x_3989_, v___x_3992_, v___x_3994_, v___x_4005_);
lean_inc_ref(v_g_3847_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1(v_g_3847_, v___x_3959_, v___x_3960_, v___x_3961_, v___x_3977_, v___x_3978_, v_val_3951_, v___x_4006_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___x_4007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4007_, 0, _res.v0);
}
v___y_3939_ = v___x_4007_;
goto v___jp_3938_;
}
}
else
{
lean_object* v___x_4009_; 
lean_dec(v___x_3964_);
lean_del_object(v___x_3957_);
lean_inc_ref(v_g_3847_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__1(v_g_3847_, v___x_3959_, v___x_3960_, v___x_3961_, v___x_3977_, v___x_3978_, v_val_3951_, v___y_3972_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___x_4009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4009_, 0, _res.v0);
}
v___y_3939_ = v___x_4009_;
goto v___jp_3938_;
}
}
else
{
uint8_t v_tag_4010_; 
lean_dec(v___y_3972_);
lean_dec(v___x_3964_);
lean_del_object(v___x_3957_);
lean_dec(v_val_3951_);
lean_dec(v___y_3908_);
lean_dec(v_dec_x3f_3849_);
lean_dec_ref(v_g_3847_);
v_tag_4010_ = 1;
struct lean_results_1 _res = {v___y_3975_, v_tag_4010_};
return _res;
}
}
else
{
uint8_t v_tag_4011_; 
lean_dec(v___x_3964_);
lean_del_object(v___x_3957_);
lean_dec(v_val_3951_);
lean_dec(v___y_3908_);
lean_dec(v_dec_x3f_3849_);
lean_dec_ref(v_g_3847_);
v_tag_4011_ = 1;
struct lean_results_1 _res = {v___y_3972_, v_tag_4011_};
return _res;
}
}
else
{
uint8_t v_tag_4012_; 
lean_dec_ref(v___x_3967_);
lean_dec(v___x_3964_);
lean_del_object(v___x_3957_);
lean_dec(v_snd_3955_);
lean_dec(v_val_3951_);
lean_dec(v___y_3908_);
lean_dec(v_dec_x3f_3849_);
lean_dec_ref(v_g_3847_);
v_tag_4012_ = 1;
struct lean_results_1 _res = {v___y_3970_, v_tag_4012_};
return _res;
}
}
}
else
{
uint8_t v_tag_4014_; 
lean_dec(v_val_3951_);
lean_dec(v___y_3908_);
lean_dec(v_dec_x3f_3849_);
lean_dec_ref(v_g_3847_);
v_tag_4014_ = 1;
struct lean_results_1 _res = {v___y_3952_, v_tag_4014_};
return _res;
}
}
else
{
lean_object* v___x_3950_; 
v___x_3950_ = lean_box(0);
v_a_3911_ = v___x_3950_;
goto v___jp_3910_;
}
v___jp_3910_:
{
if (!lean_is_scalar(v_dec_x3f_3849_))
{
lean_object* v_val_3913_; lean_object* v___x_3914_; uint8_t v___x_3915_; 
v_val_3913_ = lean_ctor_get(v_dec_x3f_3849_, 0);
lean_inc_n(v_val_3913_, 2);
lean_dec_ref_known(v_dec_x3f_3849_, 1);
v___x_3914_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__17));
v___x_3915_ = l_Lean_Syntax_isOfKind(v_val_3913_, v___x_3914_);
if (v___x_3915_ == 0)
{
lean_object* v___y_3916_; uint8_t v___y_3917_; uint8_t v_tag_3918_; 
lean_dec(v_val_3913_);
lean_dec(v_a_3911_);
lean_dec(v___y_3908_);
lean_dec_ref(v_g_3847_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
v___y_3916_ = _res.v0;
v___y_3917_ = _res.v1;
}
v_tag_3918_ = 1;
struct lean_results_1 _res = {v___y_3916_, v_tag_3918_};
return _res;
}
else
{
lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; uint8_t v___x_3922_; 
v___x_3919_ = lean_unsigned_to_nat(1u);
v___x_3920_ = l_Lean_Syntax_getArg(v_val_3913_, v___x_3919_);
v___x_3921_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkAssertionFun___closed__3));
lean_inc(v___x_3920_);
v___x_3922_ = l_Lean_Syntax_isOfKind(v___x_3920_, v___x_3921_);
if (v___x_3922_ == 0)
{
lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; 
v___x_3923_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
v___x_3924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3924_, 0, v___x_3923_);
lean_ctor_set(v___x_3924_, 1, v___x_3920_);
lean_inc_ref(v_g_3847_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0(v_val_3913_, v___y_3908_, v_g_3847_, v___x_3924_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___x_3925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3925_, 0, _res.v0);
}
v___y_3896_ = v_a_3911_;
v___y_3897_ = v___x_3925_;
goto v___jp_3895_;
}
else
{
lean_object* v___x_3926_; lean_object* v___x_3927_; uint8_t v___x_3928_; 
v___x_3926_ = lean_unsigned_to_nat(0u);
v___x_3927_ = l_Lean_Syntax_getArg(v___x_3920_, v___x_3919_);
v___x_3928_ = l_Lean_Syntax_matchesNull(v___x_3927_, v___x_3926_);
if (v___x_3928_ == 0)
{
lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; 
v___x_3929_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
v___x_3930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3929_);
lean_ctor_set(v___x_3930_, 1, v___x_3920_);
lean_inc_ref(v_g_3847_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0(v_val_3913_, v___y_3908_, v_g_3847_, v___x_3930_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___x_3931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3931_, 0, _res.v0);
}
v___y_3896_ = v_a_3911_;
v___y_3897_ = v___x_3931_;
goto v___jp_3895_;
}
else
{
lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3936_; lean_object* v___x_3937_; 
v___x_3932_ = l_Lean_Syntax_getArg(v___x_3920_, v___x_3926_);
v___x_3933_ = lean_unsigned_to_nat(3u);
v___x_3934_ = l_Lean_Syntax_getArg(v___x_3920_, v___x_3933_);
lean_dec(v___x_3920_);
v___x_3935_ = l_Lean_Syntax_getArgs(v___x_3932_);
lean_dec(v___x_3932_);
v___x_3936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3936_, 0, v___x_3935_);
lean_ctor_set(v___x_3936_, 1, v___x_3934_);
lean_inc_ref(v_g_3847_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___lam__0(v_val_3913_, v___y_3908_, v_g_3847_, v___x_3936_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___x_3937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3937_, 0, _res.v0);
}
v___y_3896_ = v_a_3911_;
v___y_3897_ = v___x_3937_;
goto v___jp_3895_;
}
}
}
}
else
{
lean_object* v___x_3912_; 
lean_dec(v___y_3908_);
v___x_3912_ = lean_box(0);
v___y_3868_ = v_a_3911_;
v_a_3869_ = v___x_3912_;
goto v___jp_3867_;
}
}
v___jp_3938_:
{
if (lean_ptr_tag(v___y_3939_) == 0)
{
lean_object* v_a_3940_; lean_object* v___x_3942_; uint8_t v_isShared_3943_; uint8_t v_isSharedCheck_3947_; 
v_a_3940_ = lean_ctor_get(v___y_3939_, 0);
v_isSharedCheck_3947_ = !lean_is_exclusive(v___y_3939_);
if (v_isSharedCheck_3947_ == 0)
{
v___x_3942_ = v___y_3939_;
v_isShared_3943_ = v_isSharedCheck_3947_;
goto v_resetjp_3941_;
}
else
{
lean_inc(v_a_3940_);
lean_dec(v___y_3939_);
v___x_3942_ = lean_box(0);
v_isShared_3943_ = v_isSharedCheck_3947_;
goto v_resetjp_3941_;
}
v_resetjp_3941_:
{
lean_object* v___x_3945_; 
if (v_isShared_3943_ == 0)
{
lean_ctor_set_tag(v___x_3942_, 1);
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
v_a_3911_ = v___x_3945_;
goto v___jp_3910_;
}
}
}
else
{
lean_object* v_a_3948_; uint8_t v_tag_3949_; 
lean_dec(v___y_3908_);
lean_dec(v_dec_x3f_3849_);
lean_dec_ref(v_g_3847_);
v_a_3948_ = lean_ctor_get(v___y_3939_, 0);
lean_inc(v_a_3948_);
lean_dec_ref_known(v___y_3939_, 1);
v_tag_3949_ = 1;
struct lean_results_1 _res = {v_a_3948_, v_tag_3949_};
return _res;
}
}
}
else
{
lean_dec(v_dec_x3f_3849_);
lean_dec(v_inv_x3f_3848_);
lean_dec_ref(v_g_3847_);
struct lean_results_1 _res = {v___y_3908_, v___y_3909_};
return _res;
}
v___jp_3858_:
{
lean_object* v___y_3862_; uint8_t v___y_3863_; 
lean_inc(v_fst_3860_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_ForInApp_mkCall(v_g_3847_, v_fst_3859_, v_fst_3860_, v_snd_3861_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_);
v___y_3862_ = _res.v0;
v___y_3863_ = _res.v1;
}
lean_dec_ref(v_snd_3861_);
lean_dec(v_fst_3859_);
if (v___y_3863_ == 0)
{
lean_object* v___x_3864_; uint8_t v_tag_3865_; 
v___x_3864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3864_, 0, v___y_3862_);
v_tag_3865_ = 0;
struct lean_results_1 _res = {v___x_3864_, v_tag_3865_};
return _res;
}
else
{
uint8_t v_tag_3866_; 
v_tag_3866_ = 1;
struct lean_results_1 _res = {v___y_3862_, v_tag_3866_};
return _res;
}
}
v___jp_3867_:
{
if (!lean_is_scalar(v___y_3868_))
{
lean_object* v_val_3879_; 
v_val_3879_ = lean_ctor_get(v___y_3868_, 0);
lean_inc(v_val_3879_);
lean_dec_ref_known(v___y_3868_, 1);
if (!lean_is_scalar(v_a_3869_))
{
lean_object* v_val_3886_; lean_object* v_fst_3887_; lean_object* v_snd_3888_; lean_object* v_snd_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; 
v_val_3886_ = lean_ctor_get(v_a_3869_, 0);
lean_inc(v_val_3886_);
lean_dec_ref_known(v_a_3869_, 1);
v_fst_3887_ = lean_ctor_get(v_val_3879_, 0);
lean_inc(v_fst_3887_);
v_snd_3888_ = lean_ctor_get(v_val_3879_, 1);
lean_inc(v_snd_3888_);
lean_dec(v_val_3879_);
v_snd_3889_ = lean_ctor_get(v_val_3886_, 1);
lean_inc(v_snd_3889_);
lean_dec(v_val_3886_);
v___x_3890_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__5));
v___x_3891_ = lean_unsigned_to_nat(2u);
v___x_3892_ = lean_mk_empty_array_with_capacity(v___x_3891_);
v___x_3893_ = lean_array_push(v___x_3892_, v_snd_3888_);
v___x_3894_ = lean_array_push(v___x_3893_, v_snd_3889_);
v_fst_3859_ = v_fst_3887_;
v_fst_3860_ = v___x_3890_;
v_snd_3861_ = v___x_3894_;
goto v___jp_3858_;
}
else
{
lean_object* v_fst_3880_; lean_object* v_snd_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; 
v_fst_3880_ = lean_ctor_get(v_val_3879_, 0);
lean_inc(v_fst_3880_);
v_snd_3881_ = lean_ctor_get(v_val_3879_, 1);
lean_inc(v_snd_3881_);
lean_dec(v_val_3879_);
v___x_3882_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__3));
v___x_3883_ = lean_unsigned_to_nat(1u);
v___x_3884_ = lean_mk_empty_array_with_capacity(v___x_3883_);
v___x_3885_ = lean_array_push(v___x_3884_, v_snd_3881_);
v_fst_3859_ = v_fst_3880_;
v_fst_3860_ = v___x_3882_;
v_snd_3861_ = v___x_3885_;
goto v___jp_3858_;
}
}
else
{
if (!lean_is_scalar(v_a_3869_))
{
lean_object* v_val_3872_; lean_object* v_fst_3873_; lean_object* v_snd_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; 
v_val_3872_ = lean_ctor_get(v_a_3869_, 0);
lean_inc(v_val_3872_);
lean_dec_ref_known(v_a_3869_, 1);
v_fst_3873_ = lean_ctor_get(v_val_3872_, 0);
lean_inc(v_fst_3873_);
v_snd_3874_ = lean_ctor_get(v_val_3872_, 1);
lean_inc(v_snd_3874_);
lean_dec(v_val_3872_);
v___x_3875_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___closed__1));
v___x_3876_ = lean_unsigned_to_nat(1u);
v___x_3877_ = lean_mk_empty_array_with_capacity(v___x_3876_);
v___x_3878_ = lean_array_push(v___x_3877_, v_snd_3874_);
v_fst_3859_ = v_fst_3873_;
v_fst_3860_ = v___x_3875_;
v_snd_3861_ = v___x_3878_;
goto v___jp_3858_;
}
else
{
lean_object* v___x_3870_; uint8_t v_tag_3871_; 
lean_dec_ref(v_g_3847_);
v___x_3870_ = lean_box(0);
v_tag_3871_ = 0;
struct lean_results_1 _res = {v___x_3870_, v_tag_3871_};
return _res;
}
}
}
v___jp_3895_:
{
if (lean_ptr_tag(v___y_3897_) == 0)
{
lean_object* v_a_3898_; lean_object* v___x_3900_; uint8_t v_isShared_3901_; uint8_t v_isSharedCheck_3905_; 
v_a_3898_ = lean_ctor_get(v___y_3897_, 0);
v_isSharedCheck_3905_ = !lean_is_exclusive(v___y_3897_);
if (v_isSharedCheck_3905_ == 0)
{
v___x_3900_ = v___y_3897_;
v_isShared_3901_ = v_isSharedCheck_3905_;
goto v_resetjp_3899_;
}
else
{
lean_inc(v_a_3898_);
lean_dec(v___y_3897_);
v___x_3900_ = lean_box(0);
v_isShared_3901_ = v_isSharedCheck_3905_;
goto v_resetjp_3899_;
}
v_resetjp_3899_:
{
lean_object* v___x_3903_; 
if (v_isShared_3901_ == 0)
{
lean_ctor_set_tag(v___x_3900_, 1);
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
v___y_3868_ = v___y_3896_;
v_a_3869_ = v___x_3903_;
goto v___jp_3867_;
}
}
}
else
{
lean_object* v_a_3906_; uint8_t v_tag_3907_; 
lean_dec(v___y_3896_);
lean_dec_ref(v_g_3847_);
v_a_3906_ = lean_ctor_get(v___y_3897_, 0);
lean_inc(v_a_3906_);
lean_dec_ref_known(v___y_3897_, 1);
v_tag_3907_ = 1;
struct lean_results_1 _res = {v_a_3906_, v_tag_3907_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget___boxed(lean_object* v_g_4015_, lean_object* v_inv_x3f_4016_, lean_object* v_dec_x3f_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_, lean_object* v_a_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_){
_start:
{
lean_object* v_res_4026_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget(v_g_4015_, v_inv_x3f_4016_, v_dec_x3f_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_);
v_res_4026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4026_, 0, _res.v0);
}
lean_dec(v_a_4024_);
lean_dec_ref(v_a_4023_);
lean_dec(v_a_4022_);
lean_dec_ref(v_a_4021_);
lean_dec(v_a_4020_);
lean_dec_ref(v_a_4019_);
lean_dec_ref(v_a_4018_);
return v_res_4026_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg___lam__0(lean_object* v_k_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v_b_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_){
_start:
{
lean_object* v___x_4037_; 
lean_inc(v___y_4035_);
lean_inc_ref(v___y_4034_);
lean_inc(v___y_4033_);
lean_inc_ref(v___y_4032_);
lean_inc(v___y_4030_);
lean_inc_ref(v___y_4029_);
lean_inc_ref(v___y_4028_);
v___x_4037_ = lean_apply_9(v_k_4027_, v_b_4031_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4037_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4037_);
lean_dec_ref(v___x_4037_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg___lam__0___boxed(lean_object* v_k_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v_b_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_){
_start:
{
lean_object* v_res_4048_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg___lam__0(v_k_4038_, v___y_4039_, v___y_4040_, v___y_4041_, v_b_4042_, v___y_4043_, v___y_4044_, v___y_4045_, v___y_4046_);
v_res_4048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4048_, 0, _res.v0);
}
lean_dec(v___y_4046_);
lean_dec_ref(v___y_4045_);
lean_dec(v___y_4044_);
lean_dec_ref(v___y_4043_);
lean_dec(v___y_4041_);
lean_dec_ref(v___y_4040_);
lean_dec_ref(v___y_4039_);
return v_res_4048_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg(lean_object* v_name_4049_, uint8_t v_bi_4050_, lean_object* v_type_4051_, lean_object* v_k_4052_, uint8_t v_kind_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_){
_start:
{
lean_object* v___f_4062_; lean_object* v___y_4063_; uint8_t v___y_4064_; 
lean_inc(v___y_4056_);
lean_inc_ref(v___y_4055_);
lean_inc_ref(v___y_4054_);
v___f_4062_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_4062_, 0, v_k_4052_);
lean_closure_set(v___f_4062_, 1, v___y_4054_);
lean_closure_set(v___f_4062_, 2, v___y_4055_);
lean_closure_set(v___f_4062_, 3, v___y_4056_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_4049_, v_bi_4050_, v_type_4051_, v___f_4062_, v_kind_4053_, v___y_4057_, v___y_4058_, v___y_4059_, v___y_4060_);
v___y_4063_ = _res.v0;
v___y_4064_ = _res.v1;
}
if (v___y_4064_ == 0)
{
struct lean_results_1 _res = {v___y_4063_, v___y_4064_};
return _res;
}
else
{
uint8_t v_tag_4065_; 
v_tag_4065_ = 1;
struct lean_results_1 _res = {v___y_4063_, v_tag_4065_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg___boxed(lean_object* v_name_4066_, lean_object* v_bi_4067_, lean_object* v_type_4068_, lean_object* v_k_4069_, lean_object* v_kind_4070_, lean_object* v___y_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_){
_start:
{
uint8_t v_bi_boxed_4079_; uint8_t v_kind_boxed_4080_; lean_object* v_res_4081_; 
v_bi_boxed_4079_ = lean_unbox(v_bi_4067_);
v_kind_boxed_4080_ = lean_unbox(v_kind_4070_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg(v_name_4066_, v_bi_boxed_4079_, v_type_4068_, v_k_4069_, v_kind_boxed_4080_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_, v___y_4076_, v___y_4077_);
v_res_4081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4081_, 0, _res.v0);
}
lean_dec(v___y_4077_);
lean_dec_ref(v___y_4076_);
lean_dec(v___y_4075_);
lean_dec_ref(v___y_4074_);
lean_dec(v___y_4073_);
lean_dec_ref(v___y_4072_);
lean_dec_ref(v___y_4071_);
return v_res_4081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4(lean_object* v_00_u03b1_4082_, lean_object* v_name_4083_, uint8_t v_bi_4084_, lean_object* v_type_4085_, lean_object* v_k_4086_, uint8_t v_kind_4087_, lean_object* v___y_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg(v_name_4083_, v_bi_4084_, v_type_4085_, v_k_4086_, v_kind_4087_, v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___boxed(lean_object* v_00_u03b1_4098_, lean_object* v_name_4099_, lean_object* v_bi_4100_, lean_object* v_type_4101_, lean_object* v_k_4102_, lean_object* v_kind_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_){
_start:
{
uint8_t v_bi_boxed_4112_; uint8_t v_kind_boxed_4113_; lean_object* v_res_4114_; 
v_bi_boxed_4112_ = lean_unbox(v_bi_4100_);
v_kind_boxed_4113_ = lean_unbox(v_kind_4103_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4(v_00_u03b1_4098_, v_name_4099_, v_bi_boxed_4112_, v_type_4101_, v_k_4102_, v_kind_boxed_4113_, v___y_4104_, v___y_4105_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_);
v_res_4114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4114_, 0, _res.v0);
}
lean_dec(v___y_4110_);
lean_dec_ref(v___y_4109_);
lean_dec(v___y_4108_);
lean_dec_ref(v___y_4107_);
lean_dec(v___y_4106_);
lean_dec_ref(v___y_4105_);
lean_dec_ref(v___y_4104_);
return v_res_4114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__0(lean_object* v_a_4115_, lean_object* v_x_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_){
_start:
{
uint8_t v_tag_4125_; 
v_tag_4125_ = 0;
struct lean_results_1 _res = {v_a_4115_, v_tag_4125_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__0___boxed(lean_object* v_a_4126_, lean_object* v_x_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_){
_start:
{
lean_object* v_res_4136_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__0(v_a_4126_, v_x_4127_, v___y_4128_, v___y_4129_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_, v___y_4134_);
v_res_4136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4136_, 0, _res.v0);
}
lean_dec(v___y_4134_);
lean_dec_ref(v___y_4133_);
lean_dec(v___y_4132_);
lean_dec_ref(v___y_4131_);
lean_dec(v___y_4130_);
lean_dec_ref(v___y_4129_);
lean_dec_ref(v___y_4128_);
lean_dec_ref(v_x_4127_);
return v_res_4136_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoFor_spec__0(lean_object* v___x_4137_, lean_object* v_as_4138_, size_t v_sz_4139_, size_t v_i_4140_, lean_object* v_b_4141_, lean_object* v___y_4142_, lean_object* v___y_4143_, lean_object* v___y_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_){
_start:
{
uint8_t v___x_4149_; 
v___x_4149_ = lean_usize_dec_lt(v_i_4140_, v_sz_4139_);
if (v___x_4149_ == 0)
{
uint8_t v_tag_4150_; 
lean_dec_ref(v___x_4137_);
v_tag_4150_ = 0;
struct lean_results_1 _res = {v_b_4141_, v_tag_4150_};
return _res;
}
else
{
lean_object* v_a_4151_; lean_object* v___x_4152_; lean_object* v___y_4153_; uint8_t v___y_4154_; 
v_a_4151_ = lean_array_uget_borrowed(v_as_4138_, v_i_4140_);
v___x_4152_ = l_Lean_Elab_Do_MutVar_getId(v_a_4151_);
{
struct lean_results_1 _res = l_Lean_Meta_getFVarFromUserName(v___x_4152_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_);
v___y_4153_ = _res.v0;
v___y_4154_ = _res.v1;
}
if (v___y_4154_ == 0)
{
lean_object* v_ident_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; uint8_t v___x_4158_; lean_object* v___y_4159_; uint8_t v___y_4160_; 
v_ident_4155_ = lean_ctor_get(v_a_4151_, 0);
v___x_4156_ = lean_box(0);
v___x_4157_ = lean_box(0);
v___x_4158_ = 0;
lean_inc(v_ident_4155_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_ident_4155_, v___y_4153_, v___x_4156_, v___x_4156_, v___x_4157_, v___x_4158_, v___x_4158_, v___y_4142_, v___y_4143_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_);
v___y_4159_ = _res.v0;
v___y_4160_ = _res.v1;
}
if (v___y_4160_ == 0)
{
lean_object* v___y_4161_; uint8_t v___y_4162_; 
lean_dec(v___y_4159_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_MutVar_stateValue(v_a_4151_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_);
v___y_4161_ = _res.v0;
v___y_4162_ = _res.v1;
}
if (v___y_4162_ == 0)
{
lean_object* v___x_4163_; 
lean_inc(v___y_4161_);
v___x_4163_ = lean_infer_type(v___y_4161_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_);
if (lean_ptr_tag(v___x_4163_) == 0)
{
lean_object* v_a_4164_; lean_object* v___y_4165_; uint8_t v___y_4166_; 
v_a_4164_ = lean_ctor_get(v___x_4163_, 0);
lean_inc(v_a_4164_);
lean_dec_ref_known(v___x_4163_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_a_4164_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_);
v___y_4165_ = _res.v0;
v___y_4166_ = _res.v1;
}
if (v___y_4166_ == 0)
{
lean_object* v_u_4167_; lean_object* v___y_4168_; uint8_t v___y_4169_; 
v_u_4167_ = lean_ctor_get(v___x_4137_, 1);
lean_inc(v_u_4167_);
{
struct lean_results_1 _res = l_Lean_Meta_isLevelDefEq(v___y_4165_, v_u_4167_, v___y_4144_, v___y_4145_, v___y_4146_, v___y_4147_);
v___y_4168_ = _res.v0;
v___y_4169_ = _res.v1;
}
if (v___y_4169_ == 0)
{
lean_object* v___x_4170_; size_t v___x_4171_; size_t v___x_4172_; 
lean_dec(v___y_4168_);
v___x_4170_ = lean_array_push(v_b_4141_, v___y_4161_);
v___x_4171_ = ((size_t)1ULL);
v___x_4172_ = lean_usize_add(v_i_4140_, v___x_4171_);
v_i_4140_ = v___x_4172_;
v_b_4141_ = v___x_4170_;
goto _start;
}
else
{
uint8_t v_tag_4175_; 
lean_dec(v___y_4161_);
lean_dec_ref(v_b_4141_);
lean_dec_ref(v___x_4137_);
v_tag_4175_ = 1;
struct lean_results_1 _res = {v___y_4168_, v_tag_4175_};
return _res;
}
}
else
{
uint8_t v_tag_4176_; 
lean_dec(v___y_4161_);
lean_dec_ref(v_b_4141_);
lean_dec_ref(v___x_4137_);
v_tag_4176_ = 1;
struct lean_results_1 _res = {v___y_4165_, v_tag_4176_};
return _res;
}
}
else
{
lean_object* v_a_4177_; uint8_t v_tag_4178_; 
lean_dec(v___y_4161_);
lean_dec_ref(v_b_4141_);
lean_dec_ref(v___x_4137_);
v_a_4177_ = lean_ctor_get(v___x_4163_, 0);
lean_inc(v_a_4177_);
lean_dec_ref_known(v___x_4163_, 1);
v_tag_4178_ = 1;
struct lean_results_1 _res = {v_a_4177_, v_tag_4178_};
return _res;
}
}
else
{
uint8_t v_tag_4179_; 
lean_dec_ref(v_b_4141_);
lean_dec_ref(v___x_4137_);
v_tag_4179_ = 1;
struct lean_results_1 _res = {v___y_4161_, v_tag_4179_};
return _res;
}
}
else
{
uint8_t v_tag_4180_; 
lean_dec_ref(v_b_4141_);
lean_dec_ref(v___x_4137_);
v_tag_4180_ = 1;
struct lean_results_1 _res = {v___y_4159_, v_tag_4180_};
return _res;
}
}
else
{
uint8_t v_tag_4181_; 
lean_dec_ref(v_b_4141_);
lean_dec_ref(v___x_4137_);
v_tag_4181_ = 1;
struct lean_results_1 _res = {v___y_4153_, v_tag_4181_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoFor_spec__0___boxed(lean_object* v___x_4182_, lean_object* v_as_4183_, lean_object* v_sz_4184_, lean_object* v_i_4185_, lean_object* v_b_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_){
_start:
{
size_t v_sz_boxed_4194_; size_t v_i_boxed_4195_; lean_object* v_res_4196_; 
v_sz_boxed_4194_ = lean_unbox_usize(v_sz_4184_);
lean_dec(v_sz_4184_);
v_i_boxed_4195_ = lean_unbox_usize(v_i_4185_);
lean_dec(v_i_4185_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoFor_spec__0(v___x_4182_, v_as_4183_, v_sz_boxed_4194_, v_i_boxed_4195_, v_b_4186_, v___y_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_);
v_res_4196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4196_, 0, _res.v0);
}
lean_dec(v___y_4192_);
lean_dec_ref(v___y_4191_);
lean_dec(v___y_4190_);
lean_dec_ref(v___y_4189_);
lean_dec(v___y_4188_);
lean_dec_ref(v___y_4187_);
lean_dec_ref(v_as_4183_);
return v_res_4196_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3(lean_object* v_x_4204_, lean_object* v_x_4205_){
_start:
{
if (!lean_is_scalar(v_x_4205_))
{
lean_object* v_head_4206_; lean_object* v_tail_4207_; lean_object* v___x_4209_; uint8_t v_isShared_4210_; uint8_t v_isSharedCheck_4229_; 
v_head_4206_ = lean_ctor_get(v_x_4205_, 0);
v_tail_4207_ = lean_ctor_get(v_x_4205_, 1);
v_isSharedCheck_4229_ = !lean_is_exclusive(v_x_4205_);
if (v_isSharedCheck_4229_ == 0)
{
v___x_4209_ = v_x_4205_;
v_isShared_4210_ = v_isSharedCheck_4229_;
goto v_resetjp_4208_;
}
else
{
lean_inc(v_tail_4207_);
lean_inc(v_head_4206_);
lean_dec(v_x_4205_);
v___x_4209_ = lean_box(0);
v_isShared_4210_ = v_isSharedCheck_4229_;
goto v_resetjp_4208_;
}
v_resetjp_4208_:
{
lean_object* v_before_4211_; lean_object* v___x_4213_; uint8_t v_isShared_4214_; uint8_t v_isSharedCheck_4227_; 
v_before_4211_ = lean_ctor_get(v_head_4206_, 0);
v_isSharedCheck_4227_ = !lean_is_exclusive(v_head_4206_);
if (v_isSharedCheck_4227_ == 0)
{
lean_object* v_unused_4228_; 
v_unused_4228_ = lean_ctor_get(v_head_4206_, 1);
lean_dec(v_unused_4228_);
v___x_4213_ = v_head_4206_;
v_isShared_4214_ = v_isSharedCheck_4227_;
goto v_resetjp_4212_;
}
else
{
lean_inc(v_before_4211_);
lean_dec(v_head_4206_);
v___x_4213_ = lean_box(0);
v_isShared_4214_ = v_isSharedCheck_4227_;
goto v_resetjp_4212_;
}
v_resetjp_4212_:
{
lean_object* v___x_4215_; lean_object* v___x_4217_; 
v___x_4215_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__0));
if (v_isShared_4214_ == 0)
{
lean_ctor_set_tag(v___x_4213_, 8);
lean_ctor_set(v___x_4213_, 1, v___x_4215_);
lean_ctor_set(v___x_4213_, 0, v_x_4204_);
v___x_4217_ = v___x_4213_;
goto v_reusejp_4216_;
}
else
{
lean_object* v_reuseFailAlloc_4226_; 
v_reuseFailAlloc_4226_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4226_, 0, v_x_4204_);
lean_ctor_set(v_reuseFailAlloc_4226_, 1, v___x_4215_);
v___x_4217_ = v_reuseFailAlloc_4226_;
goto v_reusejp_4216_;
}
v_reusejp_4216_:
{
lean_object* v___x_4218_; lean_object* v___x_4220_; 
v___x_4218_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__3));
if (v_isShared_4210_ == 0)
{
lean_ctor_set_tag(v___x_4209_, 8);
lean_ctor_set(v___x_4209_, 1, v___x_4218_);
lean_ctor_set(v___x_4209_, 0, v___x_4217_);
v___x_4220_ = v___x_4209_;
goto v_reusejp_4219_;
}
else
{
lean_object* v_reuseFailAlloc_4225_; 
v_reuseFailAlloc_4225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4225_, 0, v___x_4217_);
lean_ctor_set(v_reuseFailAlloc_4225_, 1, v___x_4218_);
v___x_4220_ = v_reuseFailAlloc_4225_;
goto v_reusejp_4219_;
}
v_reusejp_4219_:
{
lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; 
v___x_4221_ = l_Lean_MessageData_ofSyntax(v_before_4211_);
v___x_4222_ = l_Lean_indentD(v___x_4221_);
v___x_4223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4223_, 0, v___x_4220_);
lean_ctor_set(v___x_4223_, 1, v___x_4222_);
v_x_4204_ = v___x_4223_;
v_x_4205_ = v_tail_4207_;
goto _start;
}
}
}
}
}
else
{
return v_x_4204_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__11(lean_object* v_opts_4230_, lean_object* v_opt_4231_){
_start:
{
lean_object* v_name_4232_; lean_object* v_defValue_4233_; lean_object* v_map_4234_; lean_object* v___x_4235_; 
v_name_4232_ = lean_ctor_get(v_opt_4231_, 0);
v_defValue_4233_ = lean_ctor_get(v_opt_4231_, 1);
v_map_4234_ = lean_ctor_get(v_opts_4230_, 0);
v___x_4235_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_4234_, v_name_4232_);
if (!lean_is_scalar(v___x_4235_))
{
lean_object* v_val_4237_; 
v_val_4237_ = lean_ctor_get(v___x_4235_, 0);
lean_inc(v_val_4237_);
lean_dec_ref_known(v___x_4235_, 1);
if (lean_obj_tag(v_val_4237_) == 1)
{
uint8_t v_v_4238_; 
v_v_4238_ = lean_ctor_get_uint8(v_val_4237_, 0);
lean_dec_ref_known(v_val_4237_, 0);
return v_v_4238_;
}
else
{
uint8_t v___x_4239_; 
lean_dec(v_val_4237_);
v___x_4239_ = lean_unbox(v_defValue_4233_);
return v___x_4239_;
}
}
else
{
uint8_t v___x_4236_; 
v___x_4236_ = lean_unbox(v_defValue_4233_);
return v___x_4236_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__11___boxed(lean_object* v_opts_4240_, lean_object* v_opt_4241_){
_start:
{
uint8_t v_res_4242_; lean_object* v_r_4243_; 
v_res_4242_ = l_Lean_Option_get___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__11(v_opts_4240_, v_opt_4241_);
lean_dec_ref(v_opt_4241_);
lean_dec_ref(v_opts_4240_);
v_r_4243_ = lean_box(v_res_4242_);
return v_r_4243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg(lean_object* v_msgData_4249_, lean_object* v_macroStack_4250_, lean_object* v___y_4251_){
_start:
{
lean_object* v___x_4253_; lean_object* v___x_4254_; uint8_t v___x_4255_; 
v___x_4253_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4251_);
v___x_4254_ = l_Lean_Elab_pp_macroStack;
v___x_4255_ = l_Lean_Option_get___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__11(v___x_4253_, v___x_4254_);
lean_dec_ref(v___x_4253_);
if (v___x_4255_ == 0)
{
uint8_t v_tag_4256_; 
lean_dec(v_macroStack_4250_);
v_tag_4256_ = 0;
struct lean_results_1 _res = {v_msgData_4249_, v_tag_4256_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_4250_))
{
lean_object* v_head_4258_; lean_object* v_after_4259_; lean_object* v___x_4261_; uint8_t v_isShared_4262_; uint8_t v_isSharedCheck_4274_; 
v_head_4258_ = lean_ctor_get(v_macroStack_4250_, 0);
lean_inc(v_head_4258_);
v_after_4259_ = lean_ctor_get(v_head_4258_, 1);
v_isSharedCheck_4274_ = !lean_is_exclusive(v_head_4258_);
if (v_isSharedCheck_4274_ == 0)
{
lean_object* v_unused_4275_; 
v_unused_4275_ = lean_ctor_get(v_head_4258_, 0);
lean_dec(v_unused_4275_);
v___x_4261_ = v_head_4258_;
v_isShared_4262_ = v_isSharedCheck_4274_;
goto v_resetjp_4260_;
}
else
{
lean_inc(v_after_4259_);
lean_dec(v_head_4258_);
v___x_4261_ = lean_box(0);
v_isShared_4262_ = v_isSharedCheck_4274_;
goto v_resetjp_4260_;
}
v_resetjp_4260_:
{
lean_object* v___x_4263_; lean_object* v___x_4265_; 
v___x_4263_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3___closed__0));
if (v_isShared_4262_ == 0)
{
lean_ctor_set_tag(v___x_4261_, 8);
lean_ctor_set(v___x_4261_, 1, v___x_4263_);
lean_ctor_set(v___x_4261_, 0, v_msgData_4249_);
v___x_4265_ = v___x_4261_;
goto v_reusejp_4264_;
}
else
{
lean_object* v_reuseFailAlloc_4273_; 
v_reuseFailAlloc_4273_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4273_, 0, v_msgData_4249_);
lean_ctor_set(v_reuseFailAlloc_4273_, 1, v___x_4263_);
v___x_4265_ = v_reuseFailAlloc_4273_;
goto v_reusejp_4264_;
}
v_reusejp_4264_:
{
lean_object* v___x_4266_; lean_object* v___x_4267_; lean_object* v___x_4268_; lean_object* v___x_4269_; lean_object* v_msgData_4270_; lean_object* v___x_4271_; uint8_t v_tag_4272_; 
v___x_4266_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___closed__2));
v___x_4267_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4267_, 0, v___x_4265_);
lean_ctor_set(v___x_4267_, 1, v___x_4266_);
v___x_4268_ = l_Lean_MessageData_ofSyntax(v_after_4259_);
v___x_4269_ = l_Lean_indentD(v___x_4268_);
v_msgData_4270_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_4270_, 0, v___x_4267_);
lean_ctor_set(v_msgData_4270_, 1, v___x_4269_);
v___x_4271_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1_spec__3(v_msgData_4270_, v_macroStack_4250_);
v_tag_4272_ = 0;
struct lean_results_1 _res = {v___x_4271_, v_tag_4272_};
return _res;
}
}
}
else
{
uint8_t v_tag_4257_; 
v_tag_4257_ = 0;
struct lean_results_1 _res = {v_msgData_4249_, v_tag_4257_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg___boxed(lean_object* v_msgData_4276_, lean_object* v_macroStack_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_){
_start:
{
lean_object* v_res_4280_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg(v_msgData_4276_, v_macroStack_4277_, v___y_4278_);
v_res_4280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4280_, 0, _res.v0);
}
lean_dec_ref(v___y_4278_);
return v_res_4280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___redArg(lean_object* v_msg_4281_, lean_object* v___y_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_){
_start:
{
lean_object* v_ref_4289_; lean_object* v_macroStack_4290_; lean_object* v___x_4291_; lean_object* v___y_4292_; uint8_t v___y_4293_; lean_object* v___y_4294_; uint8_t v___y_4295_; lean_object* v___x_4296_; uint8_t v_tag_4297_; 
v_ref_4289_ = lean_ctor_get(v___y_4286_, 2);
v_macroStack_4290_ = lean_ctor_get(v___y_4282_, 1);
v___x_4291_ = l_Lean_Elab_getBetterRef(v_ref_4289_, v_macroStack_4290_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0_spec__1(v_msg_4281_, v___y_4284_, v___y_4285_, v___y_4286_, v___y_4287_);
v___y_4292_ = _res.v0;
v___y_4293_ = _res.v1;
}
lean_inc(v_macroStack_4290_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg(v___y_4292_, v_macroStack_4290_, v___y_4286_);
v___y_4294_ = _res.v0;
v___y_4295_ = _res.v1;
}
v___x_4296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4296_, 0, v___x_4291_);
lean_ctor_set(v___x_4296_, 1, v___y_4294_);
v_tag_4297_ = 1;
struct lean_results_1 _res = {v___x_4296_, v_tag_4297_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___redArg___boxed(lean_object* v_msg_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_){
_start:
{
lean_object* v_res_4306_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___redArg(v_msg_4298_, v___y_4299_, v___y_4300_, v___y_4301_, v___y_4302_, v___y_4303_, v___y_4304_);
v_res_4306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4306_, 0, _res.v0);
}
lean_dec(v___y_4304_);
lean_dec_ref(v___y_4303_);
lean_dec(v___y_4302_);
lean_dec_ref(v___y_4301_);
lean_dec(v___y_4300_);
lean_dec_ref(v___y_4299_);
return v_res_4306_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoFor___lam__2___closed__3(void){
_start:
{
lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; 
v___x_4312_ = lean_box(0);
v___x_4313_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__2___closed__2));
v___x_4314_ = l_Lean_mkConst(v___x_4313_, v___x_4312_);
return v___x_4314_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoFor___lam__2___closed__5(void){
_start:
{
lean_object* v___x_4316_; lean_object* v___x_4317_; 
v___x_4316_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__2___closed__4));
v___x_4317_ = l_Lean_stringToMessageData(v___x_4316_);
return v___x_4317_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoFor___lam__2___closed__7(void){
_start:
{
lean_object* v___x_4319_; lean_object* v___x_4320_; 
v___x_4319_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__2___closed__6));
v___x_4320_ = l_Lean_stringToMessageData(v___x_4319_);
return v___x_4320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__2(lean_object* v___y_4321_, lean_object* v_monadInfo_4322_, uint8_t v_returnsEarly_4323_, lean_object* v___x_4324_, lean_object* v_a_4325_, lean_object* v_e_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_){
_start:
{
lean_object* v_defs_4335_; lean_object* v___y_4336_; lean_object* v___y_4337_; lean_object* v___y_4338_; lean_object* v___y_4339_; lean_object* v___y_4340_; lean_object* v___y_4341_; lean_object* v___x_4351_; lean_object* v_returnVar_4353_; lean_object* v___y_4354_; lean_object* v___y_4355_; lean_object* v___y_4356_; lean_object* v___y_4357_; lean_object* v___y_4358_; lean_object* v___y_4359_; 
v___x_4351_ = lean_mk_empty_array_with_capacity(v___x_4324_);
if (!lean_is_scalar(v_e_4326_))
{
if (v_returnsEarly_4323_ == 0)
{
lean_object* v_val_4371_; lean_object* v___x_4372_; lean_object* v___x_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v___y_4377_; uint8_t v___y_4378_; uint8_t v_tag_4379_; 
lean_dec_ref(v___x_4351_);
lean_dec_ref(v_a_4325_);
lean_dec_ref(v_monadInfo_4322_);
v_val_4371_ = lean_ctor_get(v_e_4326_, 0);
lean_inc(v_val_4371_);
lean_dec_ref_known(v_e_4326_, 1);
v___x_4372_ = lean_obj_once(&l_Lean_Elab_Do_elabDoFor___lam__2___closed__5, &l_Lean_Elab_Do_elabDoFor___lam__2___closed__5_once, _init_l_Lean_Elab_Do_elabDoFor___lam__2___closed__5);
v___x_4373_ = l_Lean_MessageData_ofExpr(v_val_4371_);
v___x_4374_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4374_, 0, v___x_4372_);
lean_ctor_set(v___x_4374_, 1, v___x_4373_);
v___x_4375_ = lean_obj_once(&l_Lean_Elab_Do_elabDoFor___lam__2___closed__7, &l_Lean_Elab_Do_elabDoFor___lam__2___closed__7_once, _init_l_Lean_Elab_Do_elabDoFor___lam__2___closed__7);
v___x_4376_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4376_, 0, v___x_4374_);
lean_ctor_set(v___x_4376_, 1, v___x_4375_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___redArg(v___x_4376_, v___y_4327_, v___y_4328_, v___y_4329_, v___y_4330_, v___y_4331_, v___y_4332_);
v___y_4377_ = _res.v0;
v___y_4378_ = _res.v1;
}
v_tag_4379_ = 1;
struct lean_results_1 _res = {v___y_4377_, v_tag_4379_};
return _res;
}
else
{
goto v___jp_4361_;
}
}
else
{
goto v___jp_4361_;
}
v___jp_4334_:
{
size_t v_sz_4342_; size_t v___x_4343_; lean_object* v___y_4344_; uint8_t v___y_4345_; 
v_sz_4342_ = lean_array_size(v___y_4321_);
v___x_4343_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_elabDoFor_spec__0(v_monadInfo_4322_, v___y_4321_, v_sz_4342_, v___x_4343_, v_defs_4335_, v___y_4336_, v___y_4337_, v___y_4338_, v___y_4339_, v___y_4340_, v___y_4341_);
v___y_4344_ = _res.v0;
v___y_4345_ = _res.v1;
}
if (v___y_4345_ == 0)
{
if (v_returnsEarly_4323_ == 0)
{
struct lean_results_1 _res = {v___y_4344_, v___y_4345_};
return _res;
}
else
{
lean_object* v___x_4346_; uint8_t v___x_4347_; 
v___x_4346_ = lean_array_get_size(v___y_4321_);
v___x_4347_ = lean_nat_dec_eq(v___x_4346_, v___x_4324_);
if (v___x_4347_ == 0)
{
struct lean_results_1 _res = {v___y_4344_, v___y_4345_};
return _res;
}
else
{
lean_object* v___x_4348_; lean_object* v___x_4349_; uint8_t v_tag_4350_; 
v___x_4348_ = lean_obj_once(&l_Lean_Elab_Do_elabDoFor___lam__2___closed__3, &l_Lean_Elab_Do_elabDoFor___lam__2___closed__3_once, _init_l_Lean_Elab_Do_elabDoFor___lam__2___closed__3);
v___x_4349_ = lean_array_push(v___y_4344_, v___x_4348_);
v_tag_4350_ = 0;
struct lean_results_1 _res = {v___x_4349_, v_tag_4350_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_4344_, v___y_4345_};
return _res;
}
}
v___jp_4352_:
{
lean_object* v___x_4360_; 
v___x_4360_ = lean_array_push(v___x_4351_, v_returnVar_4353_);
v_defs_4335_ = v___x_4360_;
v___y_4336_ = v___y_4354_;
v___y_4337_ = v___y_4355_;
v___y_4338_ = v___y_4356_;
v___y_4339_ = v___y_4357_;
v___y_4340_ = v___y_4358_;
v___y_4341_ = v___y_4359_;
goto v___jp_4334_;
}
v___jp_4361_:
{
if (v_returnsEarly_4323_ == 0)
{
lean_dec(v_e_4326_);
lean_dec_ref(v_a_4325_);
v_defs_4335_ = v___x_4351_;
v___y_4336_ = v___y_4327_;
v___y_4337_ = v___y_4328_;
v___y_4338_ = v___y_4329_;
v___y_4339_ = v___y_4330_;
v___y_4340_ = v___y_4331_;
v___y_4341_ = v___y_4332_;
goto v___jp_4334_;
}
else
{
if (!lean_is_scalar(v_e_4326_))
{
lean_object* v_val_4366_; lean_object* v_resultType_4367_; lean_object* v___y_4368_; uint8_t v___y_4369_; 
v_val_4366_ = lean_ctor_get(v_e_4326_, 0);
lean_inc(v_val_4366_);
lean_dec_ref_known(v_e_4326_, 1);
v_resultType_4367_ = lean_ctor_get(v_a_4325_, 0);
lean_inc_ref(v_resultType_4367_);
lean_dec_ref(v_a_4325_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSome(v_resultType_4367_, v_val_4366_, v___y_4329_, v___y_4330_, v___y_4331_, v___y_4332_);
v___y_4368_ = _res.v0;
v___y_4369_ = _res.v1;
}
if (v___y_4369_ == 0)
{
v_returnVar_4353_ = v___y_4368_;
v___y_4354_ = v___y_4327_;
v___y_4355_ = v___y_4328_;
v___y_4356_ = v___y_4329_;
v___y_4357_ = v___y_4330_;
v___y_4358_ = v___y_4331_;
v___y_4359_ = v___y_4332_;
goto v___jp_4352_;
}
else
{
uint8_t v_tag_4370_; 
lean_dec_ref(v___x_4351_);
lean_dec_ref(v_monadInfo_4322_);
v_tag_4370_ = 1;
struct lean_results_1 _res = {v___y_4368_, v_tag_4370_};
return _res;
}
}
else
{
lean_object* v_resultType_4362_; lean_object* v___y_4363_; uint8_t v___y_4364_; 
v_resultType_4362_ = lean_ctor_get(v_a_4325_, 0);
lean_inc_ref(v_resultType_4362_);
lean_dec_ref(v_a_4325_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNone(v_resultType_4362_, v___y_4329_, v___y_4330_, v___y_4331_, v___y_4332_);
v___y_4363_ = _res.v0;
v___y_4364_ = _res.v1;
}
if (v___y_4364_ == 0)
{
v_returnVar_4353_ = v___y_4363_;
v___y_4354_ = v___y_4327_;
v___y_4355_ = v___y_4328_;
v___y_4356_ = v___y_4329_;
v___y_4357_ = v___y_4330_;
v___y_4358_ = v___y_4331_;
v___y_4359_ = v___y_4332_;
goto v___jp_4352_;
}
else
{
uint8_t v_tag_4365_; 
lean_dec_ref(v___x_4351_);
lean_dec_ref(v_monadInfo_4322_);
v_tag_4365_ = 1;
struct lean_results_1 _res = {v___y_4363_, v_tag_4365_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__2___boxed(lean_object* v___y_4380_, lean_object* v_monadInfo_4381_, lean_object* v_returnsEarly_4382_, lean_object* v___x_4383_, lean_object* v_a_4384_, lean_object* v_e_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_, lean_object* v___y_4392_){
_start:
{
uint8_t v_returnsEarly_boxed_4393_; lean_object* v_res_4394_; 
v_returnsEarly_boxed_4393_ = lean_unbox(v_returnsEarly_4382_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__2(v___y_4380_, v_monadInfo_4381_, v_returnsEarly_boxed_4393_, v___x_4383_, v_a_4384_, v_e_4385_, v___y_4386_, v___y_4387_, v___y_4388_, v___y_4389_, v___y_4390_, v___y_4391_);
v_res_4394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4394_, 0, _res.v0);
}
lean_dec(v___y_4391_);
lean_dec_ref(v___y_4390_);
lean_dec(v___y_4389_);
lean_dec_ref(v___y_4388_);
lean_dec(v___y_4387_);
lean_dec_ref(v___y_4386_);
lean_dec(v___x_4383_);
lean_dec_ref(v___y_4380_);
return v_res_4394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoFor_spec__2(size_t v_sz_4395_, size_t v_i_4396_, lean_object* v_bs_4397_){
_start:
{
uint8_t v___x_4398_; 
v___x_4398_ = lean_usize_dec_lt(v_i_4396_, v_sz_4395_);
if (v___x_4398_ == 0)
{
return v_bs_4397_;
}
else
{
lean_object* v_v_4399_; lean_object* v___x_4400_; lean_object* v_bs_x27_4401_; lean_object* v___x_4402_; size_t v___x_4403_; size_t v___x_4404_; lean_object* v___x_4405_; 
v_v_4399_ = lean_array_uget(v_bs_4397_, v_i_4396_);
v___x_4400_ = lean_unsigned_to_nat(0u);
v_bs_x27_4401_ = lean_array_uset(v_bs_4397_, v_i_4396_, v___x_4400_);
v___x_4402_ = l_Lean_Elab_Do_MutVar_getId(v_v_4399_);
lean_dec(v_v_4399_);
v___x_4403_ = ((size_t)1ULL);
v___x_4404_ = lean_usize_add(v_i_4396_, v___x_4403_);
v___x_4405_ = lean_array_uset(v_bs_x27_4401_, v_i_4396_, v___x_4402_);
v_i_4396_ = v___x_4404_;
v_bs_4397_ = v___x_4405_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoFor_spec__2___boxed(lean_object* v_sz_4407_, lean_object* v_i_4408_, lean_object* v_bs_4409_){
_start:
{
size_t v_sz_boxed_4410_; size_t v_i_boxed_4411_; lean_object* v_res_4412_; 
v_sz_boxed_4410_ = lean_unbox_usize(v_sz_4407_);
lean_dec(v_sz_4407_);
v_i_boxed_4411_ = lean_unbox_usize(v_i_4408_);
lean_dec(v_i_4408_);
v_res_4412_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoFor_spec__2(v_sz_boxed_4410_, v_i_boxed_4411_, v_bs_4409_);
return v_res_4412_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__1(lean_object* v_postS_4413_, lean_object* v___y_4414_, lean_object* v_fst_4415_, lean_object* v_snd_4416_, lean_object* v_k_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_, lean_object* v___y_4423_, lean_object* v___y_4424_){
_start:
{
lean_object* v___x_4426_; lean_object* v___y_4427_; uint8_t v___y_4428_; 
v___x_4426_ = l_Lean_Expr_fvarId_x21(v_postS_4413_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_4426_, v___y_4421_, v___y_4423_, v___y_4424_);
v___y_4427_ = _res.v0;
v___y_4428_ = _res.v1;
}
if (v___y_4428_ == 0)
{
size_t v_sz_4429_; size_t v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; 
v_sz_4429_ = lean_array_size(v___y_4414_);
v___x_4430_ = ((size_t)0ULL);
v___x_4431_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoFor_spec__2(v_sz_4429_, v___x_4430_, v___y_4414_);
v___x_4432_ = lean_array_to_list(v___x_4431_);
return l_Lean_Elab_Do_bindMutVarsFromTupleExpr(v___x_4432_, v_fst_4415_, v_snd_4416_, v___y_4427_, v_k_4417_, v___y_4418_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_, v___y_4423_, v___y_4424_);
}
else
{
uint8_t v_tag_4435_; 
lean_dec_ref(v_k_4417_);
lean_dec_ref(v_snd_4416_);
lean_dec_ref(v_fst_4415_);
lean_dec_ref(v___y_4414_);
v_tag_4435_ = 1;
struct lean_results_1 _res = {v___y_4427_, v_tag_4435_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__1___boxed(lean_object* v_postS_4436_, lean_object* v___y_4437_, lean_object* v_fst_4438_, lean_object* v_snd_4439_, lean_object* v_k_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_){
_start:
{
lean_object* v_res_4449_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__1(v_postS_4436_, v___y_4437_, v_fst_4438_, v_snd_4439_, v_k_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_);
v_res_4449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4449_, 0, _res.v0);
}
lean_dec(v___y_4447_);
lean_dec_ref(v___y_4446_);
lean_dec(v___y_4445_);
lean_dec_ref(v___y_4444_);
lean_dec(v___y_4443_);
lean_dec_ref(v___y_4442_);
lean_dec_ref(v___y_4441_);
lean_dec_ref(v_postS_4436_);
return v_res_4449_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__3(lean_object* v_a_4450_, lean_object* v___f_4451_, lean_object* v___x_4452_, uint8_t v___x_4453_, lean_object* v_r_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_, lean_object* v___y_4458_, lean_object* v___y_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_){
_start:
{
lean_object* v_k_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; 
v_k_4463_ = lean_ctor_get(v_a_4450_, 1);
lean_inc_ref(v_k_4463_);
lean_dec_ref(v_a_4450_);
lean_inc_ref(v_r_4454_);
v___x_4464_ = lean_apply_1(v_k_4463_, v_r_4454_);
lean_inc(v___y_4461_);
lean_inc_ref(v___y_4460_);
lean_inc(v___y_4459_);
lean_inc_ref(v___y_4458_);
lean_inc(v___y_4457_);
lean_inc_ref(v___y_4456_);
lean_inc_ref(v___y_4455_);
v___x_4465_ = lean_apply_9(v___f_4451_, v___x_4464_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_, v___y_4460_, v___y_4461_, lean_box(0));
if (lean_ptr_tag(v___x_4465_) == 0)
{
lean_object* v_a_4466_; lean_object* v___x_4467_; lean_object* v___x_4468_; uint8_t v___x_4469_; uint8_t v___x_4470_; lean_object* v___y_4471_; uint8_t v___y_4472_; 
v_a_4466_ = lean_ctor_get(v___x_4465_, 0);
lean_inc(v_a_4466_);
lean_dec_ref_known(v___x_4465_, 1);
v___x_4467_ = lean_mk_empty_array_with_capacity(v___x_4452_);
v___x_4468_ = lean_array_push(v___x_4467_, v_r_4454_);
v___x_4469_ = 0;
v___x_4470_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_4468_, v_a_4466_, v___x_4469_, v___x_4453_, v___x_4469_, v___x_4453_, v___x_4470_, v___y_4458_, v___y_4459_, v___y_4460_, v___y_4461_);
v___y_4471_ = _res.v0;
v___y_4472_ = _res.v1;
}
lean_dec_ref(v___x_4468_);
struct lean_results_1 _res = {v___y_4471_, v___y_4472_};
return _res;
}
else
{
lean_dec_ref(v_r_4454_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4465_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4465_);
lean_dec_ref(v___x_4465_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__3___boxed(lean_object* v_a_4473_, lean_object* v___f_4474_, lean_object* v___x_4475_, lean_object* v___x_4476_, lean_object* v_r_4477_, lean_object* v___y_4478_, lean_object* v___y_4479_, lean_object* v___y_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_, lean_object* v___y_4485_){
_start:
{
uint8_t v___x_75357__boxed_4486_; lean_object* v_res_4487_; 
v___x_75357__boxed_4486_ = lean_unbox(v___x_4476_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__3(v_a_4473_, v___f_4474_, v___x_4475_, v___x_75357__boxed_4486_, v_r_4477_, v___y_4478_, v___y_4479_, v___y_4480_, v___y_4481_, v___y_4482_, v___y_4483_, v___y_4484_);
v_res_4487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4487_, 0, _res.v0);
}
lean_dec(v___y_4484_);
lean_dec_ref(v___y_4483_);
lean_dec(v___y_4482_);
lean_dec_ref(v___y_4481_);
lean_dec(v___y_4480_);
lean_dec_ref(v___y_4479_);
lean_dec_ref(v___y_4478_);
lean_dec(v___x_4475_);
return v_res_4487_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___redArg(lean_object* v_name_4488_, lean_object* v_type_4489_, lean_object* v_k_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_, lean_object* v___y_4496_, lean_object* v___y_4497_){
_start:
{
uint8_t v___x_4499_; uint8_t v___x_4500_; 
v___x_4499_ = 0;
v___x_4500_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg(v_name_4488_, v___x_4499_, v_type_4489_, v_k_4490_, v___x_4500_, v___y_4491_, v___y_4492_, v___y_4493_, v___y_4494_, v___y_4495_, v___y_4496_, v___y_4497_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___redArg___boxed(lean_object* v_name_4503_, lean_object* v_type_4504_, lean_object* v_k_4505_, lean_object* v___y_4506_, lean_object* v___y_4507_, lean_object* v___y_4508_, lean_object* v___y_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_, lean_object* v___y_4512_, lean_object* v___y_4513_){
_start:
{
lean_object* v_res_4514_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___redArg(v_name_4503_, v_type_4504_, v_k_4505_, v___y_4506_, v___y_4507_, v___y_4508_, v___y_4509_, v___y_4510_, v___y_4511_, v___y_4512_);
v_res_4514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4514_, 0, _res.v0);
}
lean_dec(v___y_4512_);
lean_dec_ref(v___y_4511_);
lean_dec(v___y_4510_);
lean_dec_ref(v___y_4509_);
lean_dec(v___y_4508_);
lean_dec_ref(v___y_4507_);
lean_dec_ref(v___y_4506_);
return v_res_4514_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__4(lean_object* v___x_4527_, uint8_t v___x_4528_, uint8_t v_returnsEarly_4529_, lean_object* v_a_4530_, lean_object* v___y_4531_, lean_object* v_snd_4532_, lean_object* v___y_4533_, lean_object* v_a_4534_, lean_object* v_doBlockResultType_4535_, lean_object* v_v_4536_, lean_object* v_u_4537_, lean_object* v_postS_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_, lean_object* v___y_4545_){
_start:
{
lean_object* v_____do__lift_4548_; 
if (v_returnsEarly_4529_ == 0)
{
lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___y_4557_; uint8_t v___y_4558_; 
lean_dec(v_u_4537_);
lean_dec(v_v_4536_);
lean_dec_ref(v_doBlockResultType_4535_);
lean_dec_ref(v_a_4534_);
lean_dec_ref(v___y_4533_);
lean_dec_ref(v_snd_4532_);
v___x_4555_ = l_Lean_Expr_fvarId_x21(v_postS_4538_);
v___x_4556_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed), 9, 1);
lean_closure_set(v___x_4556_, 0, v_a_4530_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_bindMutVarsFromTuple(v___y_4531_, v___x_4555_, v___x_4556_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_);
v___y_4557_ = _res.v0;
v___y_4558_ = _res.v1;
}
if (v___y_4558_ == 0)
{
v_____do__lift_4548_ = v___y_4557_;
goto v___jp_4547_;
}
else
{
lean_dec_ref(v_postS_4538_);
lean_dec(v___x_4527_);
struct lean_results_1 _res = {v___y_4557_, v___y_4558_};
return _res;
}
}
else
{
lean_object* v___y_4559_; uint8_t v___y_4560_; 
lean_dec(v___y_4531_);
lean_inc_ref(v_postS_4538_);
{
struct lean_results_1 _res = l_Lean_Meta_getProdFields(v_postS_4538_, v_snd_4532_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_);
v___y_4559_ = _res.v0;
v___y_4560_ = _res.v1;
}
if (v___y_4560_ == 0)
{
lean_object* v_snd_4561_; lean_object* v_snd_4562_; lean_object* v_fst_4563_; lean_object* v_fst_4564_; lean_object* v_fst_4565_; lean_object* v_snd_4566_; lean_object* v___x_4568_; uint8_t v_isShared_4569_; uint8_t v_isSharedCheck_4606_; 
v_snd_4561_ = lean_ctor_get(v___y_4559_, 1);
lean_inc(v_snd_4561_);
v_snd_4562_ = lean_ctor_get(v_snd_4561_, 1);
lean_inc(v_snd_4562_);
v_fst_4563_ = lean_ctor_get(v___y_4559_, 0);
lean_inc(v_fst_4563_);
lean_dec(v___y_4559_);
v_fst_4564_ = lean_ctor_get(v_snd_4561_, 0);
lean_inc(v_fst_4564_);
lean_dec(v_snd_4561_);
v_fst_4565_ = lean_ctor_get(v_snd_4562_, 0);
v_snd_4566_ = lean_ctor_get(v_snd_4562_, 1);
v_isSharedCheck_4606_ = !lean_is_exclusive(v_snd_4562_);
if (v_isSharedCheck_4606_ == 0)
{
v___x_4568_ = v_snd_4562_;
v_isShared_4569_ = v_isSharedCheck_4606_;
goto v_resetjp_4567_;
}
else
{
lean_inc(v_snd_4566_);
lean_inc(v_fst_4565_);
lean_dec(v_snd_4562_);
v___x_4568_ = lean_box(0);
v_isShared_4569_ = v_isSharedCheck_4606_;
goto v_resetjp_4567_;
}
v_resetjp_4567_:
{
lean_object* v___f_4570_; lean_object* v___x_4571_; lean_object* v___f_4572_; lean_object* v___y_4573_; uint8_t v___y_4574_; 
lean_inc(v_snd_4566_);
lean_inc(v_fst_4565_);
lean_inc_ref(v___y_4533_);
lean_inc_ref(v_postS_4538_);
v___f_4570_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__1___boxed), 13, 4);
lean_closure_set(v___f_4570_, 0, v_postS_4538_);
lean_closure_set(v___f_4570_, 1, v___y_4533_);
lean_closure_set(v___f_4570_, 2, v_fst_4565_);
lean_closure_set(v___f_4570_, 3, v_snd_4566_);
v___x_4571_ = lean_box(v___x_4528_);
lean_inc(v___x_4527_);
lean_inc_ref(v_a_4534_);
v___f_4572_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__3___boxed), 13, 4);
lean_closure_set(v___f_4572_, 0, v_a_4534_);
lean_closure_set(v___f_4572_, 1, v___f_4570_);
lean_closure_set(v___f_4572_, 2, v___x_4527_);
lean_closure_set(v___f_4572_, 3, v___x_4571_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkMonadApp(v_doBlockResultType_4535_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_);
v___y_4573_ = _res.v0;
v___y_4574_ = _res.v1;
}
if (v___y_4574_ == 0)
{
lean_object* v_resultType_4575_; lean_object* v___x_4577_; uint8_t v_isShared_4578_; uint8_t v_isSharedCheck_4604_; 
v_resultType_4575_ = lean_ctor_get(v_a_4534_, 0);
v_isSharedCheck_4604_ = !lean_is_exclusive(v_a_4534_);
if (v_isSharedCheck_4604_ == 0)
{
lean_object* v_unused_4605_; 
v_unused_4605_ = lean_ctor_get(v_a_4534_, 1);
lean_dec(v_unused_4605_);
v___x_4577_ = v_a_4534_;
v_isShared_4578_ = v_isSharedCheck_4604_;
goto v_resetjp_4576_;
}
else
{
lean_inc(v_resultType_4575_);
lean_dec(v_a_4534_);
v___x_4577_ = lean_box(0);
v_isShared_4578_ = v_isSharedCheck_4604_;
goto v_resetjp_4576_;
}
v_resetjp_4576_:
{
lean_object* v___x_4579_; uint8_t v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4586_; 
v___x_4579_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__4___closed__0));
v___x_4580_ = 0;
v___x_4581_ = l_Lean_mkLambda(v___x_4579_, v___x_4580_, v_fst_4564_, v___y_4573_);
v___x_4582_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__4___closed__4));
v___x_4583_ = l_Lean_Level_succ___override(v_v_4536_);
v___x_4584_ = lean_box(0);
if (v_isShared_4578_ == 0)
{
lean_ctor_set_tag(v___x_4577_, 1);
lean_ctor_set(v___x_4577_, 1, v___x_4584_);
lean_ctor_set(v___x_4577_, 0, v___x_4583_);
v___x_4586_ = v___x_4577_;
goto v_reusejp_4585_;
}
else
{
lean_object* v_reuseFailAlloc_4603_; 
v_reuseFailAlloc_4603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4603_, 0, v___x_4583_);
lean_ctor_set(v_reuseFailAlloc_4603_, 1, v___x_4584_);
v___x_4586_ = v_reuseFailAlloc_4603_;
goto v_reusejp_4585_;
}
v_reusejp_4585_:
{
lean_object* v___x_4588_; 
if (v_isShared_4569_ == 0)
{
lean_ctor_set_tag(v___x_4568_, 1);
lean_ctor_set(v___x_4568_, 1, v___x_4586_);
lean_ctor_set(v___x_4568_, 0, v_u_4537_);
v___x_4588_ = v___x_4568_;
goto v_reusejp_4587_;
}
else
{
lean_object* v_reuseFailAlloc_4602_; 
v_reuseFailAlloc_4602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4602_, 0, v_u_4537_);
lean_ctor_set(v_reuseFailAlloc_4602_, 1, v___x_4586_);
v___x_4588_ = v_reuseFailAlloc_4602_;
goto v_reusejp_4587_;
}
v_reusejp_4587_:
{
lean_object* v___x_4589_; lean_object* v___x_4590_; lean_object* v___x_4591_; lean_object* v___y_4592_; uint8_t v___y_4593_; 
v___x_4589_ = l_Lean_mkConst(v___x_4582_, v___x_4588_);
lean_inc_ref(v_resultType_4575_);
v___x_4590_ = l_Lean_mkApp3(v___x_4589_, v_resultType_4575_, v___x_4581_, v_fst_4563_);
v___x_4591_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_DoElemCont_continueWithUnit___boxed), 9, 1);
lean_closure_set(v___x_4591_, 0, v_a_4530_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__1(v_postS_4538_, v___y_4533_, v_fst_4565_, v_snd_4566_, v___x_4591_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_);
v___y_4592_ = _res.v0;
v___y_4593_ = _res.v1;
}
if (v___y_4593_ == 0)
{
lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___y_4596_; uint8_t v___y_4597_; 
v___x_4594_ = l_Lean_mkSimpleThunk(v___y_4592_);
v___x_4595_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__4___closed__6));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_4595_, v___y_4544_, v___y_4545_);
v___y_4596_ = _res.v0;
v___y_4597_ = _res.v1;
}
if (v___y_4597_ == 0)
{
lean_object* v___y_4598_; uint8_t v___y_4599_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___redArg(v___y_4596_, v_resultType_4575_, v___f_4572_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_);
v___y_4598_ = _res.v0;
v___y_4599_ = _res.v1;
}
if (v___y_4599_ == 0)
{
lean_object* v___x_4600_; 
v___x_4600_ = l_Lean_mkAppB(v___x_4590_, v___y_4598_, v___x_4594_);
v_____do__lift_4548_ = v___x_4600_;
goto v___jp_4547_;
}
else
{
lean_dec_ref(v___x_4594_);
lean_dec_ref(v___x_4590_);
lean_dec_ref(v_postS_4538_);
lean_dec(v___x_4527_);
struct lean_results_1 _res = {v___y_4598_, v___y_4599_};
return _res;
}
}
else
{
uint8_t v_tag_4601_; 
lean_dec_ref(v___x_4594_);
lean_dec_ref(v___x_4590_);
lean_dec_ref(v_resultType_4575_);
lean_dec_ref(v___f_4572_);
lean_dec_ref(v_postS_4538_);
lean_dec(v___x_4527_);
v_tag_4601_ = 1;
struct lean_results_1 _res = {v___y_4596_, v_tag_4601_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4590_);
lean_dec_ref(v_resultType_4575_);
lean_dec_ref(v___f_4572_);
lean_dec_ref(v_postS_4538_);
lean_dec(v___x_4527_);
struct lean_results_1 _res = {v___y_4592_, v___y_4593_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___f_4572_);
lean_del_object(v___x_4568_);
lean_dec(v_snd_4566_);
lean_dec(v_fst_4565_);
lean_dec(v_fst_4564_);
lean_dec(v_fst_4563_);
lean_dec_ref(v_postS_4538_);
lean_dec(v_u_4537_);
lean_dec(v_v_4536_);
lean_dec_ref(v_a_4534_);
lean_dec_ref(v___y_4533_);
lean_dec_ref(v_a_4530_);
lean_dec(v___x_4527_);
struct lean_results_1 _res = {v___y_4573_, v___y_4574_};
return _res;
}
}
}
else
{
uint8_t v_tag_4607_; 
lean_dec_ref(v_postS_4538_);
lean_dec(v_u_4537_);
lean_dec(v_v_4536_);
lean_dec_ref(v_doBlockResultType_4535_);
lean_dec_ref(v_a_4534_);
lean_dec_ref(v___y_4533_);
lean_dec_ref(v_a_4530_);
lean_dec(v___x_4527_);
v_tag_4607_ = 1;
struct lean_results_1 _res = {v___y_4559_, v_tag_4607_};
return _res;
}
}
v___jp_4547_:
{
lean_object* v___x_4549_; lean_object* v___x_4550_; uint8_t v___x_4551_; uint8_t v___x_4552_; lean_object* v___y_4553_; uint8_t v___y_4554_; 
v___x_4549_ = lean_mk_empty_array_with_capacity(v___x_4527_);
lean_dec(v___x_4527_);
v___x_4550_ = lean_array_push(v___x_4549_, v_postS_4538_);
v___x_4551_ = 0;
v___x_4552_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_4550_, v_____do__lift_4548_, v___x_4551_, v___x_4528_, v___x_4551_, v___x_4528_, v___x_4552_, v___y_4542_, v___y_4543_, v___y_4544_, v___y_4545_);
v___y_4553_ = _res.v0;
v___y_4554_ = _res.v1;
}
lean_dec_ref(v___x_4550_);
struct lean_results_1 _res = {v___y_4553_, v___y_4554_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__4___boxed(lean_object** _args){
lean_object* v___x_4608_ = _args[0];
lean_object* v___x_4609_ = _args[1];
lean_object* v_returnsEarly_4610_ = _args[2];
lean_object* v_a_4611_ = _args[3];
lean_object* v___y_4612_ = _args[4];
lean_object* v_snd_4613_ = _args[5];
lean_object* v___y_4614_ = _args[6];
lean_object* v_a_4615_ = _args[7];
lean_object* v_doBlockResultType_4616_ = _args[8];
lean_object* v_v_4617_ = _args[9];
lean_object* v_u_4618_ = _args[10];
lean_object* v_postS_4619_ = _args[11];
lean_object* v___y_4620_ = _args[12];
lean_object* v___y_4621_ = _args[13];
lean_object* v___y_4622_ = _args[14];
lean_object* v___y_4623_ = _args[15];
lean_object* v___y_4624_ = _args[16];
lean_object* v___y_4625_ = _args[17];
lean_object* v___y_4626_ = _args[18];
lean_object* v___y_4627_ = _args[19];
_start:
{
uint8_t v___x_75485__boxed_4628_; uint8_t v_returnsEarly_boxed_4629_; lean_object* v_res_4630_; 
v___x_75485__boxed_4628_ = lean_unbox(v___x_4609_);
v_returnsEarly_boxed_4629_ = lean_unbox(v_returnsEarly_4610_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__4(v___x_4608_, v___x_75485__boxed_4628_, v_returnsEarly_boxed_4629_, v_a_4611_, v___y_4612_, v_snd_4613_, v___y_4614_, v_a_4615_, v_doBlockResultType_4616_, v_v_4617_, v_u_4618_, v_postS_4619_, v___y_4620_, v___y_4621_, v___y_4622_, v___y_4623_, v___y_4624_, v___y_4625_, v___y_4626_);
v_res_4630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4630_, 0, _res.v0);
}
lean_dec(v___y_4626_);
lean_dec_ref(v___y_4625_);
lean_dec(v___y_4624_);
lean_dec_ref(v___y_4623_);
lean_dec(v___y_4622_);
lean_dec_ref(v___y_4621_);
lean_dec_ref(v___y_4620_);
return v_res_4630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__5(lean_object* v___f_4632_, lean_object* v_u_4633_, lean_object* v___x_4634_, lean_object* v___x_4635_, lean_object* v_snd_4636_, lean_object* v___x_4637_, lean_object* v_e_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_, lean_object* v___y_4642_, lean_object* v___y_4643_, lean_object* v___y_4644_, lean_object* v___y_4645_){
_start:
{
lean_object* v___x_4647_; lean_object* v___x_4648_; 
v___x_4647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4647_, 0, v_e_4638_);
lean_inc(v___y_4645_);
lean_inc_ref(v___y_4644_);
lean_inc(v___y_4643_);
lean_inc_ref(v___y_4642_);
lean_inc(v___y_4641_);
lean_inc_ref(v___y_4640_);
v___x_4648_ = lean_apply_8(v___f_4632_, v___x_4647_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_, lean_box(0));
if (lean_ptr_tag(v___x_4648_) == 0)
{
lean_object* v_a_4649_; lean_object* v___y_4650_; uint8_t v___y_4651_; 
v_a_4649_ = lean_ctor_get(v___x_4648_, 0);
lean_inc(v_a_4649_);
lean_dec_ref_known(v___x_4648_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkProdMkN(v_a_4649_, v_u_4633_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_);
v___y_4650_ = _res.v0;
v___y_4651_ = _res.v1;
}
if (v___y_4651_ == 0)
{
lean_object* v_fst_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; 
v_fst_4652_ = lean_ctor_get(v___y_4650_, 0);
lean_inc(v_fst_4652_);
lean_dec(v___y_4650_);
v___x_4653_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__5___closed__0));
v___x_4654_ = l_Lean_Name_mkStr2(v___x_4634_, v___x_4653_);
v___x_4655_ = l_Lean_mkConst(v___x_4654_, v___x_4635_);
v___x_4656_ = l_Lean_mkAppB(v___x_4655_, v_snd_4636_, v_fst_4652_);
return l_Lean_Elab_Do_mkPureApp(v___x_4637_, v___x_4656_, v___y_4639_, v___y_4640_, v___y_4641_, v___y_4642_, v___y_4643_, v___y_4644_, v___y_4645_);
}
else
{
uint8_t v_tag_4659_; 
lean_dec_ref(v___x_4637_);
lean_dec_ref(v_snd_4636_);
lean_dec(v___x_4635_);
lean_dec_ref(v___x_4634_);
v_tag_4659_ = 1;
struct lean_results_1 _res = {v___y_4650_, v_tag_4659_};
return _res;
}
}
else
{
lean_object* v_a_4660_; uint8_t v_tag_4661_; 
lean_dec_ref(v___x_4637_);
lean_dec_ref(v_snd_4636_);
lean_dec(v___x_4635_);
lean_dec_ref(v___x_4634_);
lean_dec(v_u_4633_);
v_a_4660_ = lean_ctor_get(v___x_4648_, 0);
lean_inc(v_a_4660_);
lean_dec_ref_known(v___x_4648_, 1);
v_tag_4661_ = 1;
struct lean_results_1 _res = {v_a_4660_, v_tag_4661_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__5___boxed(lean_object* v___f_4662_, lean_object* v_u_4663_, lean_object* v___x_4664_, lean_object* v___x_4665_, lean_object* v_snd_4666_, lean_object* v___x_4667_, lean_object* v_e_4668_, lean_object* v___y_4669_, lean_object* v___y_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_){
_start:
{
lean_object* v_res_4677_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__5(v___f_4662_, v_u_4663_, v___x_4664_, v___x_4665_, v_snd_4666_, v___x_4667_, v_e_4668_, v___y_4669_, v___y_4670_, v___y_4671_, v___y_4672_, v___y_4673_, v___y_4674_, v___y_4675_);
v_res_4677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4677_, 0, _res.v0);
}
lean_dec(v___y_4675_);
lean_dec_ref(v___y_4674_);
lean_dec(v___y_4673_);
lean_dec_ref(v___y_4672_);
lean_dec(v___y_4671_);
lean_dec_ref(v___y_4670_);
lean_dec_ref(v___y_4669_);
return v_res_4677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__6(lean_object* v___f_4679_, lean_object* v___x_4680_, lean_object* v_u_4681_, lean_object* v___x_4682_, lean_object* v___x_4683_, lean_object* v_snd_4684_, lean_object* v___x_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_, lean_object* v___y_4690_, lean_object* v___y_4691_, lean_object* v___y_4692_){
_start:
{
lean_object* v___x_4694_; 
lean_inc(v___y_4692_);
lean_inc_ref(v___y_4691_);
lean_inc(v___y_4690_);
lean_inc_ref(v___y_4689_);
lean_inc(v___y_4688_);
lean_inc_ref(v___y_4687_);
v___x_4694_ = lean_apply_8(v___f_4679_, v___x_4680_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_, lean_box(0));
if (lean_ptr_tag(v___x_4694_) == 0)
{
lean_object* v_a_4695_; lean_object* v___y_4696_; uint8_t v___y_4697_; 
v_a_4695_ = lean_ctor_get(v___x_4694_, 0);
lean_inc(v_a_4695_);
lean_dec_ref_known(v___x_4694_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkProdMkN(v_a_4695_, v_u_4681_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_);
v___y_4696_ = _res.v0;
v___y_4697_ = _res.v1;
}
if (v___y_4697_ == 0)
{
lean_object* v_fst_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; 
v_fst_4698_ = lean_ctor_get(v___y_4696_, 0);
lean_inc(v_fst_4698_);
lean_dec(v___y_4696_);
v___x_4699_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__6___closed__0));
v___x_4700_ = l_Lean_Name_mkStr2(v___x_4682_, v___x_4699_);
v___x_4701_ = l_Lean_mkConst(v___x_4700_, v___x_4683_);
v___x_4702_ = l_Lean_mkAppB(v___x_4701_, v_snd_4684_, v_fst_4698_);
return l_Lean_Elab_Do_mkPureApp(v___x_4685_, v___x_4702_, v___y_4686_, v___y_4687_, v___y_4688_, v___y_4689_, v___y_4690_, v___y_4691_, v___y_4692_);
}
else
{
uint8_t v_tag_4705_; 
lean_dec_ref(v___x_4685_);
lean_dec_ref(v_snd_4684_);
lean_dec(v___x_4683_);
lean_dec_ref(v___x_4682_);
v_tag_4705_ = 1;
struct lean_results_1 _res = {v___y_4696_, v_tag_4705_};
return _res;
}
}
else
{
lean_object* v_a_4706_; uint8_t v_tag_4707_; 
lean_dec_ref(v___x_4685_);
lean_dec_ref(v_snd_4684_);
lean_dec(v___x_4683_);
lean_dec_ref(v___x_4682_);
lean_dec(v_u_4681_);
v_a_4706_ = lean_ctor_get(v___x_4694_, 0);
lean_inc(v_a_4706_);
lean_dec_ref_known(v___x_4694_, 1);
v_tag_4707_ = 1;
struct lean_results_1 _res = {v_a_4706_, v_tag_4707_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__6___boxed(lean_object* v___f_4708_, lean_object* v___x_4709_, lean_object* v_u_4710_, lean_object* v___x_4711_, lean_object* v___x_4712_, lean_object* v_snd_4713_, lean_object* v___x_4714_, lean_object* v___y_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_, lean_object* v___y_4720_, lean_object* v___y_4721_, lean_object* v___y_4722_){
_start:
{
lean_object* v_res_4723_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__6(v___f_4708_, v___x_4709_, v_u_4710_, v___x_4711_, v___x_4712_, v_snd_4713_, v___x_4714_, v___y_4715_, v___y_4716_, v___y_4717_, v___y_4718_, v___y_4719_, v___y_4720_, v___y_4721_);
v_res_4723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4723_, 0, _res.v0);
}
lean_dec(v___y_4721_);
lean_dec_ref(v___y_4720_);
lean_dec(v___y_4719_);
lean_dec_ref(v___y_4718_);
lean_dec(v___y_4717_);
lean_dec_ref(v___y_4716_);
lean_dec_ref(v___y_4715_);
return v_res_4723_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__7(lean_object* v___f_4724_, lean_object* v___x_4725_, lean_object* v_u_4726_, lean_object* v___x_4727_, lean_object* v___x_4728_, lean_object* v_snd_4729_, lean_object* v___x_4730_, lean_object* v___y_4731_, lean_object* v___y_4732_, lean_object* v___y_4733_, lean_object* v___y_4734_, lean_object* v___y_4735_, lean_object* v___y_4736_, lean_object* v___y_4737_){
_start:
{
lean_object* v___x_4739_; 
lean_inc(v___y_4737_);
lean_inc_ref(v___y_4736_);
lean_inc(v___y_4735_);
lean_inc_ref(v___y_4734_);
lean_inc(v___y_4733_);
lean_inc_ref(v___y_4732_);
v___x_4739_ = lean_apply_8(v___f_4724_, v___x_4725_, v___y_4732_, v___y_4733_, v___y_4734_, v___y_4735_, v___y_4736_, v___y_4737_, lean_box(0));
if (lean_ptr_tag(v___x_4739_) == 0)
{
lean_object* v_a_4740_; lean_object* v___y_4741_; uint8_t v___y_4742_; 
v_a_4740_ = lean_ctor_get(v___x_4739_, 0);
lean_inc(v_a_4740_);
lean_dec_ref_known(v___x_4739_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkProdMkN(v_a_4740_, v_u_4726_, v___y_4734_, v___y_4735_, v___y_4736_, v___y_4737_);
v___y_4741_ = _res.v0;
v___y_4742_ = _res.v1;
}
if (v___y_4742_ == 0)
{
lean_object* v_fst_4743_; lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v___x_4746_; lean_object* v___x_4747_; 
v_fst_4743_ = lean_ctor_get(v___y_4741_, 0);
lean_inc(v_fst_4743_);
lean_dec(v___y_4741_);
v___x_4744_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__5___closed__0));
v___x_4745_ = l_Lean_Name_mkStr2(v___x_4727_, v___x_4744_);
v___x_4746_ = l_Lean_mkConst(v___x_4745_, v___x_4728_);
v___x_4747_ = l_Lean_mkAppB(v___x_4746_, v_snd_4729_, v_fst_4743_);
return l_Lean_Elab_Do_mkPureApp(v___x_4730_, v___x_4747_, v___y_4731_, v___y_4732_, v___y_4733_, v___y_4734_, v___y_4735_, v___y_4736_, v___y_4737_);
}
else
{
uint8_t v_tag_4750_; 
lean_dec_ref(v___x_4730_);
lean_dec_ref(v_snd_4729_);
lean_dec(v___x_4728_);
lean_dec_ref(v___x_4727_);
v_tag_4750_ = 1;
struct lean_results_1 _res = {v___y_4741_, v_tag_4750_};
return _res;
}
}
else
{
lean_object* v_a_4751_; uint8_t v_tag_4752_; 
lean_dec_ref(v___x_4730_);
lean_dec_ref(v_snd_4729_);
lean_dec(v___x_4728_);
lean_dec_ref(v___x_4727_);
lean_dec(v_u_4726_);
v_a_4751_ = lean_ctor_get(v___x_4739_, 0);
lean_inc(v_a_4751_);
lean_dec_ref_known(v___x_4739_, 1);
v_tag_4752_ = 1;
struct lean_results_1 _res = {v_a_4751_, v_tag_4752_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__7___boxed(lean_object* v___f_4753_, lean_object* v___x_4754_, lean_object* v_u_4755_, lean_object* v___x_4756_, lean_object* v___x_4757_, lean_object* v_snd_4758_, lean_object* v___x_4759_, lean_object* v___y_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_, lean_object* v___y_4763_, lean_object* v___y_4764_, lean_object* v___y_4765_, lean_object* v___y_4766_, lean_object* v___y_4767_){
_start:
{
lean_object* v_res_4768_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__7(v___f_4753_, v___x_4754_, v_u_4755_, v___x_4756_, v___x_4757_, v_snd_4758_, v___x_4759_, v___y_4760_, v___y_4761_, v___y_4762_, v___y_4763_, v___y_4764_, v___y_4765_, v___y_4766_);
v_res_4768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4768_, 0, _res.v0);
}
lean_dec(v___y_4766_);
lean_dec_ref(v___y_4765_);
lean_dec(v___y_4764_);
lean_dec_ref(v___y_4763_);
lean_dec(v___y_4762_);
lean_dec_ref(v___y_4761_);
lean_dec_ref(v___y_4760_);
return v_res_4768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__8(lean_object* v___x_4769_, lean_object* v___f_4770_, lean_object* v___f_4771_, lean_object* v___x_4772_, lean_object* v___x_4773_, lean_object* v___y_4774_, lean_object* v___y_4775_, lean_object* v___y_4776_, lean_object* v___y_4777_, lean_object* v___y_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_){
_start:
{
lean_object* v_monadInfo_4782_; lean_object* v_mutVars_4783_; lean_object* v_mutVarDefs_4784_; lean_object* v_contInfo_4785_; uint8_t v_deadCode_4786_; lean_object* v_ops_4787_; lean_object* v_controlInfoCache_4788_; lean_object* v___x_4790_; uint8_t v_isShared_4791_; uint8_t v_isSharedCheck_4797_; 
v_monadInfo_4782_ = lean_ctor_get(v___y_4774_, 0);
v_mutVars_4783_ = lean_ctor_get(v___y_4774_, 1);
v_mutVarDefs_4784_ = lean_ctor_get(v___y_4774_, 2);
v_contInfo_4785_ = lean_ctor_get(v___y_4774_, 4);
v_deadCode_4786_ = lean_ctor_get_uint8(v___y_4774_, sizeof(void*)*7);
v_ops_4787_ = lean_ctor_get(v___y_4774_, 5);
v_controlInfoCache_4788_ = lean_ctor_get(v___y_4774_, 6);
v_isSharedCheck_4797_ = !lean_is_exclusive(v___y_4774_);
if (v_isSharedCheck_4797_ == 0)
{
lean_object* v_unused_4798_; 
v_unused_4798_ = lean_ctor_get(v___y_4774_, 3);
lean_dec(v_unused_4798_);
v___x_4790_ = v___y_4774_;
v_isShared_4791_ = v_isSharedCheck_4797_;
goto v_resetjp_4789_;
}
else
{
lean_inc(v_controlInfoCache_4788_);
lean_inc(v_ops_4787_);
lean_inc(v_contInfo_4785_);
lean_inc(v_mutVarDefs_4784_);
lean_inc(v_mutVars_4783_);
lean_inc(v_monadInfo_4782_);
lean_dec(v___y_4774_);
v___x_4790_ = lean_box(0);
v_isShared_4791_ = v_isSharedCheck_4797_;
goto v_resetjp_4789_;
}
v_resetjp_4789_:
{
lean_object* v___x_4793_; 
if (v_isShared_4791_ == 0)
{
lean_ctor_set(v___x_4790_, 3, v___x_4769_);
v___x_4793_ = v___x_4790_;
goto v_reusejp_4792_;
}
else
{
lean_object* v_reuseFailAlloc_4796_; 
v_reuseFailAlloc_4796_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4796_, 0, v_monadInfo_4782_);
lean_ctor_set(v_reuseFailAlloc_4796_, 1, v_mutVars_4783_);
lean_ctor_set(v_reuseFailAlloc_4796_, 2, v_mutVarDefs_4784_);
lean_ctor_set(v_reuseFailAlloc_4796_, 3, v___x_4769_);
lean_ctor_set(v_reuseFailAlloc_4796_, 4, v_contInfo_4785_);
lean_ctor_set(v_reuseFailAlloc_4796_, 5, v_ops_4787_);
lean_ctor_set(v_reuseFailAlloc_4796_, 6, v_controlInfoCache_4788_);
lean_ctor_set_uint8(v_reuseFailAlloc_4796_, sizeof(void*)*7, v_deadCode_4786_);
v___x_4793_ = v_reuseFailAlloc_4796_;
goto v_reusejp_4792_;
}
v_reusejp_4792_:
{
lean_object* v___y_4794_; uint8_t v___y_4795_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_enterLoopBody___redArg(v___f_4770_, v___f_4771_, v___x_4772_, v___x_4773_, v___x_4793_, v___y_4775_, v___y_4776_, v___y_4777_, v___y_4778_, v___y_4779_, v___y_4780_);
v___y_4794_ = _res.v0;
v___y_4795_ = _res.v1;
}
lean_dec_ref(v___x_4793_);
struct lean_results_1 _res = {v___y_4794_, v___y_4795_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__8___boxed(lean_object* v___x_4799_, lean_object* v___f_4800_, lean_object* v___f_4801_, lean_object* v___x_4802_, lean_object* v___x_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_){
_start:
{
lean_object* v_res_4812_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__8(v___x_4799_, v___f_4800_, v___f_4801_, v___x_4802_, v___x_4803_, v___y_4804_, v___y_4805_, v___y_4806_, v___y_4807_, v___y_4808_, v___y_4809_, v___y_4810_);
v_res_4812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4812_, 0, _res.v0);
}
lean_dec(v___y_4810_);
lean_dec_ref(v___y_4809_);
lean_dec(v___y_4808_);
lean_dec_ref(v___y_4807_);
lean_dec(v___y_4806_);
lean_dec_ref(v___y_4805_);
return v_res_4812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__9(lean_object* v_a_4816_, lean_object* v_a_4817_, lean_object* v_u_4818_, lean_object* v_snd_4819_, lean_object* v___f_4820_, lean_object* v___x_4821_, lean_object* v_body_4822_, uint8_t v___x_4823_, lean_object* v___y_4824_, lean_object* v_xh_4825_, lean_object* v_loopS_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_, lean_object* v___y_4830_, lean_object* v___y_4831_, lean_object* v___y_4832_, lean_object* v___y_4833_){
_start:
{
lean_object* v_resultType_4835_; lean_object* v___x_4837_; uint8_t v_isShared_4838_; uint8_t v_isSharedCheck_4873_; 
v_resultType_4835_ = lean_ctor_get(v_a_4816_, 0);
v_isSharedCheck_4873_ = !lean_is_exclusive(v_a_4816_);
if (v_isSharedCheck_4873_ == 0)
{
lean_object* v_unused_4874_; 
v_unused_4874_ = lean_ctor_get(v_a_4816_, 1);
lean_dec(v_unused_4874_);
v___x_4837_ = v_a_4816_;
v_isShared_4838_ = v_isSharedCheck_4873_;
goto v_resetjp_4836_;
}
else
{
lean_inc(v_resultType_4835_);
lean_dec(v_a_4816_);
v___x_4837_ = lean_box(0);
v_isShared_4838_ = v_isSharedCheck_4873_;
goto v_resetjp_4836_;
}
v_resetjp_4836_:
{
lean_object* v_resultName_4839_; lean_object* v_resultType_4840_; lean_object* v___x_4842_; uint8_t v_isShared_4843_; uint8_t v_isSharedCheck_4871_; 
v_resultName_4839_ = lean_ctor_get(v_a_4817_, 0);
v_resultType_4840_ = lean_ctor_get(v_a_4817_, 1);
v_isSharedCheck_4871_ = !lean_is_exclusive(v_a_4817_);
if (v_isSharedCheck_4871_ == 0)
{
lean_object* v_unused_4872_; 
v_unused_4872_ = lean_ctor_get(v_a_4817_, 2);
lean_dec(v_unused_4872_);
v___x_4842_ = v_a_4817_;
v_isShared_4843_ = v_isSharedCheck_4871_;
goto v_resetjp_4841_;
}
else
{
lean_inc(v_resultType_4840_);
lean_inc(v_resultName_4839_);
lean_dec(v_a_4817_);
v___x_4842_ = lean_box(0);
v_isShared_4843_ = v_isSharedCheck_4871_;
goto v_resetjp_4841_;
}
v_resetjp_4841_:
{
lean_object* v___x_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___f_4851_; lean_object* v___f_4852_; lean_object* v___f_4853_; lean_object* v___x_4855_; 
v___x_4844_ = l_Lean_Expr_fvarId_x21(v_loopS_4826_);
v___x_4845_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__9___closed__0));
v___x_4846_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__9___closed__1));
v___x_4847_ = lean_box(0);
lean_inc_n(v_u_4818_, 3);
v___x_4848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4848_, 0, v_u_4818_);
lean_ctor_set(v___x_4848_, 1, v___x_4847_);
lean_inc_ref_n(v___x_4848_, 3);
v___x_4849_ = l_Lean_mkConst(v___x_4846_, v___x_4848_);
lean_inc_ref_n(v_snd_4819_, 3);
v___x_4850_ = l_Lean_Expr_app___override(v___x_4849_, v_snd_4819_);
lean_inc_ref_n(v___x_4850_, 3);
lean_inc_ref_n(v___f_4820_, 2);
v___f_4851_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__5___boxed), 15, 6);
lean_closure_set(v___f_4851_, 0, v___f_4820_);
lean_closure_set(v___f_4851_, 1, v_u_4818_);
lean_closure_set(v___f_4851_, 2, v___x_4845_);
lean_closure_set(v___f_4851_, 3, v___x_4848_);
lean_closure_set(v___f_4851_, 4, v_snd_4819_);
lean_closure_set(v___f_4851_, 5, v___x_4850_);
lean_inc(v___x_4821_);
v___f_4852_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__6___boxed), 15, 7);
lean_closure_set(v___f_4852_, 0, v___f_4820_);
lean_closure_set(v___f_4852_, 1, v___x_4821_);
lean_closure_set(v___f_4852_, 2, v_u_4818_);
lean_closure_set(v___f_4852_, 3, v___x_4845_);
lean_closure_set(v___f_4852_, 4, v___x_4848_);
lean_closure_set(v___f_4852_, 5, v_snd_4819_);
lean_closure_set(v___f_4852_, 6, v___x_4850_);
v___f_4853_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__7___boxed), 15, 7);
lean_closure_set(v___f_4853_, 0, v___f_4820_);
lean_closure_set(v___f_4853_, 1, v___x_4821_);
lean_closure_set(v___f_4853_, 2, v_u_4818_);
lean_closure_set(v___f_4853_, 3, v___x_4845_);
lean_closure_set(v___f_4853_, 4, v___x_4848_);
lean_closure_set(v___f_4853_, 5, v_snd_4819_);
lean_closure_set(v___f_4853_, 6, v___x_4850_);
if (v_isShared_4838_ == 0)
{
lean_ctor_set(v___x_4837_, 1, v___f_4851_);
v___x_4855_ = v___x_4837_;
goto v_reusejp_4854_;
}
else
{
lean_object* v_reuseFailAlloc_4870_; 
v_reuseFailAlloc_4870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4870_, 0, v_resultType_4835_);
lean_ctor_set(v_reuseFailAlloc_4870_, 1, v___f_4851_);
v___x_4855_ = v_reuseFailAlloc_4870_;
goto v_reusejp_4854_;
}
v_reusejp_4854_:
{
uint8_t v___x_4856_; lean_object* v___x_4858_; 
v___x_4856_ = 1;
lean_inc_ref(v___f_4852_);
if (v_isShared_4843_ == 0)
{
lean_ctor_set(v___x_4842_, 2, v___f_4852_);
v___x_4858_ = v___x_4842_;
goto v_reusejp_4857_;
}
else
{
lean_object* v_reuseFailAlloc_4869_; 
v_reuseFailAlloc_4869_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4869_, 0, v_resultName_4839_);
lean_ctor_set(v_reuseFailAlloc_4869_, 1, v_resultType_4840_);
lean_ctor_set(v_reuseFailAlloc_4869_, 2, v___f_4852_);
v___x_4858_ = v_reuseFailAlloc_4869_;
goto v_reusejp_4857_;
}
v_reusejp_4857_:
{
lean_object* v___x_4859_; lean_object* v___x_4860_; lean_object* v___f_4861_; lean_object* v___y_4862_; uint8_t v___y_4863_; 
lean_ctor_set_uint8(v___x_4858_, sizeof(void*)*3, v___x_4856_);
v___x_4859_ = lean_box(v___x_4823_);
v___x_4860_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoSeq___boxed), 11, 3);
lean_closure_set(v___x_4860_, 0, v_body_4822_);
lean_closure_set(v___x_4860_, 1, v___x_4858_);
lean_closure_set(v___x_4860_, 2, v___x_4859_);
v___f_4861_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__8___boxed), 13, 5);
lean_closure_set(v___f_4861_, 0, v___x_4850_);
lean_closure_set(v___f_4861_, 1, v___f_4853_);
lean_closure_set(v___f_4861_, 2, v___f_4852_);
lean_closure_set(v___f_4861_, 3, v___x_4855_);
lean_closure_set(v___f_4861_, 4, v___x_4860_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_bindMutVarsFromTuple(v___y_4824_, v___x_4844_, v___f_4861_, v___y_4827_, v___y_4828_, v___y_4829_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
v___y_4862_ = _res.v0;
v___y_4863_ = _res.v1;
}
if (v___y_4863_ == 0)
{
lean_object* v___x_4864_; uint8_t v___x_4865_; uint8_t v___x_4866_; lean_object* v___y_4867_; uint8_t v___y_4868_; 
v___x_4864_ = lean_array_push(v_xh_4825_, v_loopS_4826_);
v___x_4865_ = 0;
v___x_4866_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_4864_, v___y_4862_, v___x_4865_, v___x_4823_, v___x_4865_, v___x_4823_, v___x_4866_, v___y_4830_, v___y_4831_, v___y_4832_, v___y_4833_);
v___y_4867_ = _res.v0;
v___y_4868_ = _res.v1;
}
lean_dec_ref(v___x_4864_);
struct lean_results_1 _res = {v___y_4867_, v___y_4868_};
return _res;
}
else
{
lean_dec_ref(v_loopS_4826_);
lean_dec_ref(v_xh_4825_);
struct lean_results_1 _res = {v___y_4862_, v___y_4863_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__9___boxed(lean_object** _args){
lean_object* v_a_4875_ = _args[0];
lean_object* v_a_4876_ = _args[1];
lean_object* v_u_4877_ = _args[2];
lean_object* v_snd_4878_ = _args[3];
lean_object* v___f_4879_ = _args[4];
lean_object* v___x_4880_ = _args[5];
lean_object* v_body_4881_ = _args[6];
lean_object* v___x_4882_ = _args[7];
lean_object* v___y_4883_ = _args[8];
lean_object* v_xh_4884_ = _args[9];
lean_object* v_loopS_4885_ = _args[10];
lean_object* v___y_4886_ = _args[11];
lean_object* v___y_4887_ = _args[12];
lean_object* v___y_4888_ = _args[13];
lean_object* v___y_4889_ = _args[14];
lean_object* v___y_4890_ = _args[15];
lean_object* v___y_4891_ = _args[16];
lean_object* v___y_4892_ = _args[17];
lean_object* v___y_4893_ = _args[18];
_start:
{
uint8_t v___x_75974__boxed_4894_; lean_object* v_res_4895_; 
v___x_75974__boxed_4894_ = lean_unbox(v___x_4882_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__9(v_a_4875_, v_a_4876_, v_u_4877_, v_snd_4878_, v___f_4879_, v___x_4880_, v_body_4881_, v___x_75974__boxed_4894_, v___y_4883_, v_xh_4884_, v_loopS_4885_, v___y_4886_, v___y_4887_, v___y_4888_, v___y_4889_, v___y_4890_, v___y_4891_, v___y_4892_);
v_res_4895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4895_, 0, _res.v0);
}
lean_dec(v___y_4892_);
lean_dec_ref(v___y_4891_);
lean_dec(v___y_4890_);
lean_dec_ref(v___y_4889_);
lean_dec(v___y_4888_);
lean_dec_ref(v___y_4887_);
lean_dec_ref(v___y_4886_);
return v_res_4895_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__10(lean_object* v_a_4896_, lean_object* v_a_4897_, lean_object* v_u_4898_, lean_object* v_snd_4899_, lean_object* v___f_4900_, lean_object* v___x_4901_, lean_object* v_body_4902_, uint8_t v___x_4903_, lean_object* v___y_4904_, lean_object* v_a_4905_, lean_object* v___x_4906_, lean_object* v___x_4907_, lean_object* v_x_4908_, lean_object* v_h_x3f_4909_, lean_object* v___x_4910_, lean_object* v_xh_4911_, lean_object* v___y_4912_, lean_object* v___y_4913_, lean_object* v___y_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_){
_start:
{
lean_object* v___x_4920_; lean_object* v___f_4921_; lean_object* v___x_4927_; lean_object* v___y_4928_; uint8_t v___y_4929_; 
v___x_4920_ = lean_box(v___x_4903_);
lean_inc_ref(v_xh_4911_);
lean_inc_ref(v_snd_4899_);
v___f_4921_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__9___boxed), 19, 10);
lean_closure_set(v___f_4921_, 0, v_a_4896_);
lean_closure_set(v___f_4921_, 1, v_a_4897_);
lean_closure_set(v___f_4921_, 2, v_u_4898_);
lean_closure_set(v___f_4921_, 3, v_snd_4899_);
lean_closure_set(v___f_4921_, 4, v___f_4900_);
lean_closure_set(v___f_4921_, 5, v___x_4901_);
lean_closure_set(v___f_4921_, 6, v_body_4902_);
lean_closure_set(v___f_4921_, 7, v___x_4920_);
lean_closure_set(v___f_4921_, 8, v___y_4904_);
lean_closure_set(v___f_4921_, 9, v_xh_4911_);
v___x_4927_ = lean_array_get_borrowed(v___x_4906_, v_xh_4911_, v___x_4907_);
lean_inc(v___x_4927_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v_x_4908_, v___x_4927_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
v___y_4928_ = _res.v0;
v___y_4929_ = _res.v1;
}
if (v___y_4929_ == 0)
{
lean_dec(v___y_4928_);
if (lean_obj_tag(v_h_x3f_4909_) == 1)
{
lean_object* v_val_4930_; lean_object* v___x_4931_; lean_object* v___y_4932_; uint8_t v___y_4933_; 
v_val_4930_ = lean_ctor_get(v_h_x3f_4909_, 0);
lean_inc(v_val_4930_);
lean_dec_ref_known(v_h_x3f_4909_, 1);
v___x_4931_ = lean_array_get(v___x_4906_, v_xh_4911_, v___x_4910_);
lean_dec_ref(v_xh_4911_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addLocalVarInfo(v_val_4930_, v___x_4931_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
v___y_4932_ = _res.v0;
v___y_4933_ = _res.v1;
}
if (v___y_4933_ == 0)
{
lean_dec(v___y_4932_);
goto v___jp_4922_;
}
else
{
uint8_t v_tag_4934_; 
lean_dec_ref(v___f_4921_);
lean_dec(v_a_4905_);
lean_dec_ref(v_snd_4899_);
v_tag_4934_ = 1;
struct lean_results_1 _res = {v___y_4932_, v_tag_4934_};
return _res;
}
}
else
{
lean_dec_ref(v_xh_4911_);
lean_dec(v_h_x3f_4909_);
goto v___jp_4922_;
}
}
else
{
uint8_t v_tag_4935_; 
lean_dec_ref(v___f_4921_);
lean_dec_ref(v_xh_4911_);
lean_dec(v_h_x3f_4909_);
lean_dec(v_a_4905_);
lean_dec_ref(v_snd_4899_);
v_tag_4935_ = 1;
struct lean_results_1 _res = {v___y_4928_, v_tag_4935_};
return _res;
}
v___jp_4922_:
{
uint8_t v___x_4923_; uint8_t v___x_4924_; 
v___x_4923_ = 0;
v___x_4924_ = 1;
return l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg(v_a_4905_, v___x_4923_, v_snd_4899_, v___f_4921_, v___x_4924_, v___y_4912_, v___y_4913_, v___y_4914_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__10___boxed(lean_object** _args){
lean_object* v_a_4936_ = _args[0];
lean_object* v_a_4937_ = _args[1];
lean_object* v_u_4938_ = _args[2];
lean_object* v_snd_4939_ = _args[3];
lean_object* v___f_4940_ = _args[4];
lean_object* v___x_4941_ = _args[5];
lean_object* v_body_4942_ = _args[6];
lean_object* v___x_4943_ = _args[7];
lean_object* v___y_4944_ = _args[8];
lean_object* v_a_4945_ = _args[9];
lean_object* v___x_4946_ = _args[10];
lean_object* v___x_4947_ = _args[11];
lean_object* v_x_4948_ = _args[12];
lean_object* v_h_x3f_4949_ = _args[13];
lean_object* v___x_4950_ = _args[14];
lean_object* v_xh_4951_ = _args[15];
lean_object* v___y_4952_ = _args[16];
lean_object* v___y_4953_ = _args[17];
lean_object* v___y_4954_ = _args[18];
lean_object* v___y_4955_ = _args[19];
lean_object* v___y_4956_ = _args[20];
lean_object* v___y_4957_ = _args[21];
lean_object* v___y_4958_ = _args[22];
lean_object* v___y_4959_ = _args[23];
_start:
{
uint8_t v___x_76104__boxed_4960_; lean_object* v_res_4961_; 
v___x_76104__boxed_4960_ = lean_unbox(v___x_4943_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__10(v_a_4936_, v_a_4937_, v_u_4938_, v_snd_4939_, v___f_4940_, v___x_4941_, v_body_4942_, v___x_76104__boxed_4960_, v___y_4944_, v_a_4945_, v___x_4946_, v___x_4947_, v_x_4948_, v_h_x3f_4949_, v___x_4950_, v_xh_4951_, v___y_4952_, v___y_4953_, v___y_4954_, v___y_4955_, v___y_4956_, v___y_4957_, v___y_4958_);
v_res_4961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4961_, 0, _res.v0);
}
lean_dec(v___y_4958_);
lean_dec_ref(v___y_4957_);
lean_dec(v___y_4956_);
lean_dec_ref(v___y_4955_);
lean_dec(v___y_4954_);
lean_dec_ref(v___y_4953_);
lean_dec_ref(v___y_4952_);
lean_dec(v___x_4950_);
lean_dec(v___x_4947_);
lean_dec_ref(v___x_4946_);
return v_res_4961_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor___lam__11(lean_object* v_a_4967_, lean_object* v_a_4968_, lean_object* v___x_4969_, lean_object* v___x_4970_, lean_object* v_a_4971_, lean_object* v_a_4972_, lean_object* v_val_4973_, lean_object* v_a_4974_, lean_object* v_x_4975_, lean_object* v___y_4976_, lean_object* v___y_4977_, lean_object* v___y_4978_, lean_object* v___y_4979_, lean_object* v___y_4980_, lean_object* v___y_4981_, lean_object* v___y_4982_){
_start:
{
lean_object* v___x_4984_; lean_object* v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; uint8_t v_tag_4991_; 
v___x_4984_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___lam__11___closed__2));
v___x_4985_ = lean_box(0);
v___x_4986_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4986_, 0, v_a_4967_);
lean_ctor_set(v___x_4986_, 1, v___x_4985_);
v___x_4987_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4987_, 0, v_a_4968_);
lean_ctor_set(v___x_4987_, 1, v___x_4986_);
v___x_4988_ = l_Lean_mkConst(v___x_4984_, v___x_4987_);
v___x_4989_ = lean_array_get_borrowed(v___x_4969_, v_x_4975_, v___x_4970_);
lean_inc(v___x_4989_);
v___x_4990_ = l_Lean_mkApp5(v___x_4988_, v_a_4971_, v_a_4972_, v_val_4973_, v_a_4974_, v___x_4989_);
v_tag_4991_ = 0;
struct lean_results_1 _res = {v___x_4990_, v_tag_4991_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___lam__11___boxed(lean_object** _args){
lean_object* v_a_4992_ = _args[0];
lean_object* v_a_4993_ = _args[1];
lean_object* v___x_4994_ = _args[2];
lean_object* v___x_4995_ = _args[3];
lean_object* v_a_4996_ = _args[4];
lean_object* v_a_4997_ = _args[5];
lean_object* v_val_4998_ = _args[6];
lean_object* v_a_4999_ = _args[7];
lean_object* v_x_5000_ = _args[8];
lean_object* v___y_5001_ = _args[9];
lean_object* v___y_5002_ = _args[10];
lean_object* v___y_5003_ = _args[11];
lean_object* v___y_5004_ = _args[12];
lean_object* v___y_5005_ = _args[13];
lean_object* v___y_5006_ = _args[14];
lean_object* v___y_5007_ = _args[15];
lean_object* v___y_5008_ = _args[16];
_start:
{
lean_object* v_res_5009_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor___lam__11(v_a_4992_, v_a_4993_, v___x_4994_, v___x_4995_, v_a_4996_, v_a_4997_, v_val_4998_, v_a_4999_, v_x_5000_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_, v___y_5005_, v___y_5006_, v___y_5007_);
v_res_5009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5009_, 0, _res.v0);
}
lean_dec(v___y_5007_);
lean_dec_ref(v___y_5006_);
lean_dec(v___y_5005_);
lean_dec_ref(v___y_5004_);
lean_dec(v___y_5003_);
lean_dec_ref(v___y_5002_);
lean_dec_ref(v___y_5001_);
lean_dec_ref(v_x_5000_);
lean_dec(v___x_4995_);
lean_dec_ref(v___x_4994_);
return v_res_5009_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__7(lean_object* v_a_5010_, lean_object* v_as_5011_, size_t v_i_5012_, size_t v_stop_5013_, lean_object* v_b_5014_){
_start:
{
lean_object* v___y_5016_; uint8_t v___x_5020_; 
v___x_5020_ = lean_usize_dec_eq(v_i_5012_, v_stop_5013_);
if (v___x_5020_ == 0)
{
lean_object* v_reassigns_5021_; lean_object* v___x_5022_; lean_object* v___x_5023_; uint8_t v___x_5024_; 
v_reassigns_5021_ = lean_ctor_get(v_a_5010_, 1);
v___x_5022_ = lean_array_uget_borrowed(v_as_5011_, v_i_5012_);
v___x_5023_ = l_Lean_Elab_Do_MutVar_getId(v___x_5022_);
v___x_5024_ = l_Lean_NameSet_contains(v_reassigns_5021_, v___x_5023_);
lean_dec(v___x_5023_);
if (v___x_5024_ == 0)
{
v___y_5016_ = v_b_5014_;
goto v___jp_5015_;
}
else
{
lean_object* v___x_5025_; 
lean_inc(v___x_5022_);
v___x_5025_ = lean_array_push(v_b_5014_, v___x_5022_);
v___y_5016_ = v___x_5025_;
goto v___jp_5015_;
}
}
else
{
return v_b_5014_;
}
v___jp_5015_:
{
size_t v___x_5017_; size_t v___x_5018_; 
v___x_5017_ = ((size_t)1ULL);
v___x_5018_ = lean_usize_add(v_i_5012_, v___x_5017_);
v_i_5012_ = v___x_5018_;
v_b_5014_ = v___y_5016_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__7___boxed(lean_object* v_a_5026_, lean_object* v_as_5027_, lean_object* v_i_5028_, lean_object* v_stop_5029_, lean_object* v_b_5030_){
_start:
{
size_t v_i_boxed_5031_; size_t v_stop_boxed_5032_; lean_object* v_res_5033_; 
v_i_boxed_5031_ = lean_unbox_usize(v_i_5028_);
lean_dec(v_i_5028_);
v_stop_boxed_5032_ = lean_unbox_usize(v_stop_5029_);
lean_dec(v_stop_5029_);
v_res_5033_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__7(v_a_5026_, v_as_5027_, v_i_boxed_5031_, v_stop_boxed_5032_, v_b_5030_);
lean_dec_ref(v_as_5027_);
lean_dec_ref(v_a_5026_);
return v_res_5033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__0(lean_object* v___x_5034_, lean_object* v___x_5035_, lean_object* v_a_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_, lean_object* v___y_5039_, lean_object* v___y_5040_, lean_object* v___y_5041_, lean_object* v___y_5042_, lean_object* v___y_5043_){
_start:
{
lean_object* v___x_74662__overap_5045_; lean_object* v___x_5046_; 
v___x_74662__overap_5045_ = l_instInhabitedOfMonad___redArg(v___x_5034_, v___x_5035_);
lean_inc(v___y_5043_);
lean_inc_ref(v___y_5042_);
lean_inc(v___y_5041_);
lean_inc_ref(v___y_5040_);
lean_inc(v___y_5039_);
lean_inc_ref(v___y_5038_);
lean_inc_ref(v___y_5037_);
v___x_5046_ = lean_apply_8(v___x_74662__overap_5045_, v___y_5037_, v___y_5038_, v___y_5039_, v___y_5040_, v___y_5041_, v___y_5042_, v___y_5043_, lean_box(0));
return v___x_5046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__0___boxed(lean_object* v___x_5047_, lean_object* v___x_5048_, lean_object* v_a_5049_, lean_object* v___y_5050_, lean_object* v___y_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_, lean_object* v___y_5055_, lean_object* v___y_5056_, lean_object* v___y_5057_){
_start:
{
lean_object* v_res_5058_; 
v_res_5058_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__0(v___x_5047_, v___x_5048_, v_a_5049_, v___y_5050_, v___y_5051_, v___y_5052_, v___y_5053_, v___y_5054_, v___y_5055_, v___y_5056_);
lean_dec(v___y_5056_);
lean_dec_ref(v___y_5055_);
lean_dec(v___y_5054_);
lean_dec_ref(v___y_5053_);
lean_dec(v___y_5052_);
lean_dec_ref(v___y_5051_);
lean_dec_ref(v___y_5050_);
lean_dec_ref(v_a_5049_);
return v_res_5058_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__0(void){
_start:
{
lean_object* v___x_5059_; 
v___x_5059_ = l_instMonadEIO___redArg();
return v___x_5059_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__1(void){
_start:
{
lean_object* v___x_5060_; lean_object* v___x_5061_; 
v___x_5060_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__0, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__0_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__0);
v___x_5061_ = l_StateRefT_x27_instMonad___redArg(v___x_5060_);
return v___x_5061_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__1___boxed(lean_object* v_acc_5068_, lean_object* v_declInfos_5069_, lean_object* v_k_5070_, lean_object* v_kind_5071_, lean_object* v_x_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_, lean_object* v___y_5075_, lean_object* v___y_5076_, lean_object* v___y_5077_, lean_object* v___y_5078_, lean_object* v___y_5079_, lean_object* v___y_5080_){
_start:
{
uint8_t v_kind_boxed_5081_; lean_object* v_res_5082_; 
v_kind_boxed_5081_ = lean_unbox(v_kind_5071_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__1(v_acc_5068_, v_declInfos_5069_, v_k_5070_, v_kind_boxed_5081_, v_x_5072_, v___y_5073_, v___y_5074_, v___y_5075_, v___y_5076_, v___y_5077_, v___y_5078_, v___y_5079_);
v_res_5082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5082_, 0, _res.v0);
}
lean_dec(v___y_5079_);
lean_dec_ref(v___y_5078_);
lean_dec(v___y_5077_);
lean_dec_ref(v___y_5076_);
lean_dec(v___y_5075_);
lean_dec_ref(v___y_5074_);
lean_dec_ref(v___y_5073_);
return v_res_5082_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9(lean_object* v_declInfos_5083_, lean_object* v_k_5084_, uint8_t v_kind_5085_, lean_object* v_acc_5086_, lean_object* v___y_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_, lean_object* v___y_5090_, lean_object* v___y_5091_, lean_object* v___y_5092_, lean_object* v___y_5093_){
_start:
{
lean_object* v___x_5095_; lean_object* v_toApplicative_5096_; lean_object* v_toFunctor_5097_; lean_object* v_toSeq_5098_; lean_object* v_toSeqLeft_5099_; lean_object* v_toSeqRight_5100_; lean_object* v___f_5101_; lean_object* v___f_5102_; lean_object* v___f_5103_; lean_object* v___f_5104_; lean_object* v___x_5105_; lean_object* v___f_5106_; lean_object* v___f_5107_; lean_object* v___f_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v_toApplicative_5112_; lean_object* v___x_5114_; uint8_t v_isShared_5115_; uint8_t v_isSharedCheck_5194_; 
v___x_5095_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__1);
v_toApplicative_5096_ = lean_ctor_get(v___x_5095_, 0);
v_toFunctor_5097_ = lean_ctor_get(v_toApplicative_5096_, 0);
v_toSeq_5098_ = lean_ctor_get(v_toApplicative_5096_, 2);
v_toSeqLeft_5099_ = lean_ctor_get(v_toApplicative_5096_, 3);
v_toSeqRight_5100_ = lean_ctor_get(v_toApplicative_5096_, 4);
v___f_5101_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__2));
v___f_5102_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__3));
lean_inc_ref_n(v_toFunctor_5097_, 2);
v___f_5103_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5103_, 0, v_toFunctor_5097_);
v___f_5104_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5104_, 0, v_toFunctor_5097_);
v___x_5105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5105_, 0, v___f_5103_);
lean_ctor_set(v___x_5105_, 1, v___f_5104_);
lean_inc(v_toSeqRight_5100_);
v___f_5106_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5106_, 0, v_toSeqRight_5100_);
lean_inc(v_toSeqLeft_5099_);
v___f_5107_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5107_, 0, v_toSeqLeft_5099_);
lean_inc(v_toSeq_5098_);
v___f_5108_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5108_, 0, v_toSeq_5098_);
v___x_5109_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_5109_, 0, v___x_5105_);
lean_ctor_set(v___x_5109_, 1, v___f_5101_);
lean_ctor_set(v___x_5109_, 2, v___f_5108_);
lean_ctor_set(v___x_5109_, 3, v___f_5107_);
lean_ctor_set(v___x_5109_, 4, v___f_5106_);
v___x_5110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5110_, 0, v___x_5109_);
lean_ctor_set(v___x_5110_, 1, v___f_5102_);
v___x_5111_ = l_StateRefT_x27_instMonad___redArg(v___x_5110_);
v_toApplicative_5112_ = lean_ctor_get(v___x_5111_, 0);
v_isSharedCheck_5194_ = !lean_is_exclusive(v___x_5111_);
if (v_isSharedCheck_5194_ == 0)
{
lean_object* v_unused_5195_; 
v_unused_5195_ = lean_ctor_get(v___x_5111_, 1);
lean_dec(v_unused_5195_);
v___x_5114_ = v___x_5111_;
v_isShared_5115_ = v_isSharedCheck_5194_;
goto v_resetjp_5113_;
}
else
{
lean_inc(v_toApplicative_5112_);
lean_dec(v___x_5111_);
v___x_5114_ = lean_box(0);
v_isShared_5115_ = v_isSharedCheck_5194_;
goto v_resetjp_5113_;
}
v_resetjp_5113_:
{
lean_object* v_toFunctor_5116_; lean_object* v_toSeq_5117_; lean_object* v_toSeqLeft_5118_; lean_object* v_toSeqRight_5119_; lean_object* v___x_5121_; uint8_t v_isShared_5122_; uint8_t v_isSharedCheck_5192_; 
v_toFunctor_5116_ = lean_ctor_get(v_toApplicative_5112_, 0);
v_toSeq_5117_ = lean_ctor_get(v_toApplicative_5112_, 2);
v_toSeqLeft_5118_ = lean_ctor_get(v_toApplicative_5112_, 3);
v_toSeqRight_5119_ = lean_ctor_get(v_toApplicative_5112_, 4);
v_isSharedCheck_5192_ = !lean_is_exclusive(v_toApplicative_5112_);
if (v_isSharedCheck_5192_ == 0)
{
lean_object* v_unused_5193_; 
v_unused_5193_ = lean_ctor_get(v_toApplicative_5112_, 1);
lean_dec(v_unused_5193_);
v___x_5121_ = v_toApplicative_5112_;
v_isShared_5122_ = v_isSharedCheck_5192_;
goto v_resetjp_5120_;
}
else
{
lean_inc(v_toSeqRight_5119_);
lean_inc(v_toSeqLeft_5118_);
lean_inc(v_toSeq_5117_);
lean_inc(v_toFunctor_5116_);
lean_dec(v_toApplicative_5112_);
v___x_5121_ = lean_box(0);
v_isShared_5122_ = v_isSharedCheck_5192_;
goto v_resetjp_5120_;
}
v_resetjp_5120_:
{
lean_object* v___f_5123_; lean_object* v___f_5124_; lean_object* v___f_5125_; lean_object* v___f_5126_; lean_object* v___x_5127_; lean_object* v___f_5128_; lean_object* v___f_5129_; lean_object* v___f_5130_; lean_object* v___x_5132_; 
v___f_5123_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__4));
v___f_5124_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__5));
lean_inc_ref(v_toFunctor_5116_);
v___f_5125_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5125_, 0, v_toFunctor_5116_);
v___f_5126_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5126_, 0, v_toFunctor_5116_);
v___x_5127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5127_, 0, v___f_5125_);
lean_ctor_set(v___x_5127_, 1, v___f_5126_);
v___f_5128_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5128_, 0, v_toSeqRight_5119_);
v___f_5129_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5129_, 0, v_toSeqLeft_5118_);
v___f_5130_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5130_, 0, v_toSeq_5117_);
if (v_isShared_5122_ == 0)
{
lean_ctor_set(v___x_5121_, 4, v___f_5128_);
lean_ctor_set(v___x_5121_, 3, v___f_5129_);
lean_ctor_set(v___x_5121_, 2, v___f_5130_);
lean_ctor_set(v___x_5121_, 1, v___f_5123_);
lean_ctor_set(v___x_5121_, 0, v___x_5127_);
v___x_5132_ = v___x_5121_;
goto v_reusejp_5131_;
}
else
{
lean_object* v_reuseFailAlloc_5191_; 
v_reuseFailAlloc_5191_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5191_, 0, v___x_5127_);
lean_ctor_set(v_reuseFailAlloc_5191_, 1, v___f_5123_);
lean_ctor_set(v_reuseFailAlloc_5191_, 2, v___f_5130_);
lean_ctor_set(v_reuseFailAlloc_5191_, 3, v___f_5129_);
lean_ctor_set(v_reuseFailAlloc_5191_, 4, v___f_5128_);
v___x_5132_ = v_reuseFailAlloc_5191_;
goto v_reusejp_5131_;
}
v_reusejp_5131_:
{
lean_object* v___x_5134_; 
if (v_isShared_5115_ == 0)
{
lean_ctor_set(v___x_5114_, 1, v___f_5124_);
lean_ctor_set(v___x_5114_, 0, v___x_5132_);
v___x_5134_ = v___x_5114_;
goto v_reusejp_5133_;
}
else
{
lean_object* v_reuseFailAlloc_5190_; 
v_reuseFailAlloc_5190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5190_, 0, v___x_5132_);
lean_ctor_set(v_reuseFailAlloc_5190_, 1, v___f_5124_);
v___x_5134_ = v_reuseFailAlloc_5190_;
goto v_reusejp_5133_;
}
v_reusejp_5133_:
{
lean_object* v___x_5135_; lean_object* v_toApplicative_5136_; lean_object* v___x_5138_; uint8_t v_isShared_5139_; uint8_t v_isSharedCheck_5188_; 
v___x_5135_ = l_StateRefT_x27_instMonad___redArg(v___x_5134_);
v_toApplicative_5136_ = lean_ctor_get(v___x_5135_, 0);
v_isSharedCheck_5188_ = !lean_is_exclusive(v___x_5135_);
if (v_isSharedCheck_5188_ == 0)
{
lean_object* v_unused_5189_; 
v_unused_5189_ = lean_ctor_get(v___x_5135_, 1);
lean_dec(v_unused_5189_);
v___x_5138_ = v___x_5135_;
v_isShared_5139_ = v_isSharedCheck_5188_;
goto v_resetjp_5137_;
}
else
{
lean_inc(v_toApplicative_5136_);
lean_dec(v___x_5135_);
v___x_5138_ = lean_box(0);
v_isShared_5139_ = v_isSharedCheck_5188_;
goto v_resetjp_5137_;
}
v_resetjp_5137_:
{
lean_object* v_toFunctor_5140_; lean_object* v_toSeq_5141_; lean_object* v_toSeqLeft_5142_; lean_object* v_toSeqRight_5143_; lean_object* v___x_5145_; uint8_t v_isShared_5146_; uint8_t v_isSharedCheck_5186_; 
v_toFunctor_5140_ = lean_ctor_get(v_toApplicative_5136_, 0);
v_toSeq_5141_ = lean_ctor_get(v_toApplicative_5136_, 2);
v_toSeqLeft_5142_ = lean_ctor_get(v_toApplicative_5136_, 3);
v_toSeqRight_5143_ = lean_ctor_get(v_toApplicative_5136_, 4);
v_isSharedCheck_5186_ = !lean_is_exclusive(v_toApplicative_5136_);
if (v_isSharedCheck_5186_ == 0)
{
lean_object* v_unused_5187_; 
v_unused_5187_ = lean_ctor_get(v_toApplicative_5136_, 1);
lean_dec(v_unused_5187_);
v___x_5145_ = v_toApplicative_5136_;
v_isShared_5146_ = v_isSharedCheck_5186_;
goto v_resetjp_5144_;
}
else
{
lean_inc(v_toSeqRight_5143_);
lean_inc(v_toSeqLeft_5142_);
lean_inc(v_toSeq_5141_);
lean_inc(v_toFunctor_5140_);
lean_dec(v_toApplicative_5136_);
v___x_5145_ = lean_box(0);
v_isShared_5146_ = v_isSharedCheck_5186_;
goto v_resetjp_5144_;
}
v_resetjp_5144_:
{
lean_object* v___f_5147_; lean_object* v___f_5148_; lean_object* v___f_5149_; lean_object* v___f_5150_; lean_object* v___x_5151_; lean_object* v___f_5152_; lean_object* v___f_5153_; lean_object* v___f_5154_; lean_object* v___x_5156_; 
v___f_5147_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__6));
v___f_5148_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___closed__7));
lean_inc_ref(v_toFunctor_5140_);
v___f_5149_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_5149_, 0, v_toFunctor_5140_);
v___f_5150_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5150_, 0, v_toFunctor_5140_);
v___x_5151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5151_, 0, v___f_5149_);
lean_ctor_set(v___x_5151_, 1, v___f_5150_);
v___f_5152_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_5152_, 0, v_toSeqRight_5143_);
v___f_5153_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_5153_, 0, v_toSeqLeft_5142_);
v___f_5154_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_5154_, 0, v_toSeq_5141_);
if (v_isShared_5146_ == 0)
{
lean_ctor_set(v___x_5145_, 4, v___f_5152_);
lean_ctor_set(v___x_5145_, 3, v___f_5153_);
lean_ctor_set(v___x_5145_, 2, v___f_5154_);
lean_ctor_set(v___x_5145_, 1, v___f_5147_);
lean_ctor_set(v___x_5145_, 0, v___x_5151_);
v___x_5156_ = v___x_5145_;
goto v_reusejp_5155_;
}
else
{
lean_object* v_reuseFailAlloc_5185_; 
v_reuseFailAlloc_5185_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5185_, 0, v___x_5151_);
lean_ctor_set(v_reuseFailAlloc_5185_, 1, v___f_5147_);
lean_ctor_set(v_reuseFailAlloc_5185_, 2, v___f_5154_);
lean_ctor_set(v_reuseFailAlloc_5185_, 3, v___f_5153_);
lean_ctor_set(v_reuseFailAlloc_5185_, 4, v___f_5152_);
v___x_5156_ = v_reuseFailAlloc_5185_;
goto v_reusejp_5155_;
}
v_reusejp_5155_:
{
lean_object* v___x_5158_; 
if (v_isShared_5139_ == 0)
{
lean_ctor_set(v___x_5138_, 1, v___f_5148_);
lean_ctor_set(v___x_5138_, 0, v___x_5156_);
v___x_5158_ = v___x_5138_;
goto v_reusejp_5157_;
}
else
{
lean_object* v_reuseFailAlloc_5184_; 
v_reuseFailAlloc_5184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5184_, 0, v___x_5156_);
lean_ctor_set(v_reuseFailAlloc_5184_, 1, v___f_5148_);
v___x_5158_ = v_reuseFailAlloc_5184_;
goto v_reusejp_5157_;
}
v_reusejp_5157_:
{
lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; uint8_t v___x_5162_; 
v___x_5159_ = l_ReaderT_instMonad___redArg(v___x_5158_);
v___x_5160_ = lean_array_get_size(v_acc_5086_);
v___x_5161_ = lean_array_get_size(v_declInfos_5083_);
v___x_5162_ = lean_nat_dec_lt(v___x_5160_, v___x_5161_);
if (v___x_5162_ == 0)
{
lean_object* v___x_5163_; 
lean_dec_ref(v___x_5159_);
lean_dec_ref(v_declInfos_5083_);
lean_inc(v___y_5093_);
lean_inc_ref(v___y_5092_);
lean_inc(v___y_5091_);
lean_inc_ref(v___y_5090_);
lean_inc(v___y_5089_);
lean_inc_ref(v___y_5088_);
lean_inc_ref(v___y_5087_);
v___x_5163_ = lean_apply_9(v_k_5084_, v_acc_5086_, v___y_5087_, v___y_5088_, v___y_5089_, v___y_5090_, v___y_5091_, v___y_5092_, v___y_5093_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5163_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5163_);
lean_dec_ref(v___x_5163_);
return _res;
}
else
{
lean_object* v___x_5164_; uint8_t v___x_5165_; lean_object* v___x_5166_; lean_object* v___f_5167_; lean_object* v___f_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; lean_object* v___x_5171_; lean_object* v___x_5172_; lean_object* v_snd_5173_; lean_object* v_fst_5174_; lean_object* v_fst_5175_; lean_object* v_snd_5176_; lean_object* v___x_5177_; lean_object* v___f_5178_; lean_object* v___x_5179_; 
v___x_5164_ = lean_box(0);
v___x_5165_ = 0;
v___x_5166_ = l_Lean_instInhabitedExpr;
v___f_5167_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__0___boxed), 11, 2);
lean_closure_set(v___f_5167_, 0, v___x_5159_);
lean_closure_set(v___f_5167_, 1, v___x_5166_);
v___f_5168_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_5168_, 0, v___f_5167_);
v___x_5169_ = lean_box(v___x_5165_);
v___x_5170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5170_, 0, v___x_5169_);
lean_ctor_set(v___x_5170_, 1, v___f_5168_);
v___x_5171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5171_, 0, v___x_5164_);
lean_ctor_set(v___x_5171_, 1, v___x_5170_);
v___x_5172_ = lean_array_get(v___x_5171_, v_declInfos_5083_, v___x_5160_);
lean_dec_ref_known(v___x_5171_, 2);
v_snd_5173_ = lean_ctor_get(v___x_5172_, 1);
lean_inc(v_snd_5173_);
v_fst_5174_ = lean_ctor_get(v___x_5172_, 0);
lean_inc(v_fst_5174_);
lean_dec(v___x_5172_);
v_fst_5175_ = lean_ctor_get(v_snd_5173_, 0);
lean_inc(v_fst_5175_);
v_snd_5176_ = lean_ctor_get(v_snd_5173_, 1);
lean_inc(v_snd_5176_);
lean_dec(v_snd_5173_);
v___x_5177_ = lean_box(v_kind_5085_);
lean_inc_ref(v_acc_5086_);
v___f_5178_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__1___boxed), 13, 4);
lean_closure_set(v___f_5178_, 0, v_acc_5086_);
lean_closure_set(v___f_5178_, 1, v_declInfos_5083_);
lean_closure_set(v___f_5178_, 2, v_k_5084_);
lean_closure_set(v___f_5178_, 3, v___x_5177_);
lean_inc(v___y_5093_);
lean_inc_ref(v___y_5092_);
lean_inc(v___y_5091_);
lean_inc_ref(v___y_5090_);
lean_inc(v___y_5089_);
lean_inc_ref(v___y_5088_);
lean_inc_ref(v___y_5087_);
v___x_5179_ = lean_apply_9(v_snd_5176_, v_acc_5086_, v___y_5087_, v___y_5088_, v___y_5089_, v___y_5090_, v___y_5091_, v___y_5092_, v___y_5093_, lean_box(0));
if (lean_ptr_tag(v___x_5179_) == 0)
{
lean_object* v_a_5180_; uint8_t v___x_5181_; 
v_a_5180_ = lean_ctor_get(v___x_5179_, 0);
lean_inc(v_a_5180_);
lean_dec_ref_known(v___x_5179_, 1);
v___x_5181_ = lean_unbox(v_fst_5175_);
lean_dec(v_fst_5175_);
return l_Lean_Meta_withLocalDecl___at___00Lean_Elab_Do_elabDoFor_spec__4___redArg(v_fst_5174_, v___x_5181_, v_a_5180_, v___f_5178_, v_kind_5085_, v___y_5087_, v___y_5088_, v___y_5089_, v___y_5090_, v___y_5091_, v___y_5092_, v___y_5093_);
}
else
{
lean_dec_ref(v___f_5178_);
lean_dec(v_fst_5175_);
lean_dec(v_fst_5174_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_5179_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_5179_);
lean_dec_ref(v___x_5179_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___lam__1(lean_object* v_acc_5196_, lean_object* v_declInfos_5197_, lean_object* v_k_5198_, uint8_t v_kind_5199_, lean_object* v_x_5200_, lean_object* v___y_5201_, lean_object* v___y_5202_, lean_object* v___y_5203_, lean_object* v___y_5204_, lean_object* v___y_5205_, lean_object* v___y_5206_, lean_object* v___y_5207_){
_start:
{
lean_object* v___x_5209_; 
v___x_5209_ = lean_array_push(v_acc_5196_, v_x_5200_);
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9(v_declInfos_5197_, v_k_5198_, v_kind_5199_, v___x_5209_, v___y_5201_, v___y_5202_, v___y_5203_, v___y_5204_, v___y_5205_, v___y_5206_, v___y_5207_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9___boxed(lean_object* v_declInfos_5212_, lean_object* v_k_5213_, lean_object* v_kind_5214_, lean_object* v_acc_5215_, lean_object* v___y_5216_, lean_object* v___y_5217_, lean_object* v___y_5218_, lean_object* v___y_5219_, lean_object* v___y_5220_, lean_object* v___y_5221_, lean_object* v___y_5222_, lean_object* v___y_5223_){
_start:
{
uint8_t v_kind_boxed_5224_; lean_object* v_res_5225_; 
v_kind_boxed_5224_ = lean_unbox(v_kind_5214_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9(v_declInfos_5212_, v_k_5213_, v_kind_boxed_5224_, v_acc_5215_, v___y_5216_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_, v___y_5221_, v___y_5222_);
v_res_5225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5225_, 0, _res.v0);
}
lean_dec(v___y_5222_);
lean_dec_ref(v___y_5221_);
lean_dec(v___y_5220_);
lean_dec_ref(v___y_5219_);
lean_dec(v___y_5218_);
lean_dec_ref(v___y_5217_);
lean_dec_ref(v___y_5216_);
return v_res_5225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7(lean_object* v_declInfos_5228_, lean_object* v_k_5229_, uint8_t v_kind_5230_, lean_object* v___y_5231_, lean_object* v___y_5232_, lean_object* v___y_5233_, lean_object* v___y_5234_, lean_object* v___y_5235_, lean_object* v___y_5236_, lean_object* v___y_5237_){
_start:
{
lean_object* v___x_5239_; 
v___x_5239_ = ((lean_object*)(l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7___closed__0));
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7_spec__9(v_declInfos_5228_, v_k_5229_, v_kind_5230_, v___x_5239_, v___y_5231_, v___y_5232_, v___y_5233_, v___y_5234_, v___y_5235_, v___y_5236_, v___y_5237_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7___boxed(lean_object* v_declInfos_5242_, lean_object* v_k_5243_, lean_object* v_kind_5244_, lean_object* v___y_5245_, lean_object* v___y_5246_, lean_object* v___y_5247_, lean_object* v___y_5248_, lean_object* v___y_5249_, lean_object* v___y_5250_, lean_object* v___y_5251_, lean_object* v___y_5252_){
_start:
{
uint8_t v_kind_boxed_5253_; lean_object* v_res_5254_; 
v_kind_boxed_5253_ = lean_unbox(v_kind_5244_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7(v_declInfos_5242_, v_k_5243_, v_kind_boxed_5253_, v___y_5245_, v___y_5246_, v___y_5247_, v___y_5248_, v___y_5249_, v___y_5250_, v___y_5251_);
v_res_5254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5254_, 0, _res.v0);
}
lean_dec(v___y_5251_);
lean_dec_ref(v___y_5250_);
lean_dec(v___y_5249_);
lean_dec_ref(v___y_5248_);
lean_dec(v___y_5247_);
lean_dec_ref(v___y_5246_);
lean_dec_ref(v___y_5245_);
return v_res_5254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__6(size_t v_sz_5255_, size_t v_i_5256_, lean_object* v_bs_5257_){
_start:
{
uint8_t v___x_5258_; 
v___x_5258_ = lean_usize_dec_lt(v_i_5256_, v_sz_5255_);
if (v___x_5258_ == 0)
{
return v_bs_5257_;
}
else
{
lean_object* v_v_5259_; lean_object* v_fst_5260_; lean_object* v_snd_5261_; lean_object* v___x_5263_; uint8_t v_isShared_5264_; uint8_t v_isSharedCheck_5277_; 
v_v_5259_ = lean_array_uget(v_bs_5257_, v_i_5256_);
v_fst_5260_ = lean_ctor_get(v_v_5259_, 0);
v_snd_5261_ = lean_ctor_get(v_v_5259_, 1);
v_isSharedCheck_5277_ = !lean_is_exclusive(v_v_5259_);
if (v_isSharedCheck_5277_ == 0)
{
v___x_5263_ = v_v_5259_;
v_isShared_5264_ = v_isSharedCheck_5277_;
goto v_resetjp_5262_;
}
else
{
lean_inc(v_snd_5261_);
lean_inc(v_fst_5260_);
lean_dec(v_v_5259_);
v___x_5263_ = lean_box(0);
v_isShared_5264_ = v_isSharedCheck_5277_;
goto v_resetjp_5262_;
}
v_resetjp_5262_:
{
lean_object* v___x_5265_; lean_object* v_bs_x27_5266_; uint8_t v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5270_; 
v___x_5265_ = lean_unsigned_to_nat(0u);
v_bs_x27_5266_ = lean_array_uset(v_bs_5257_, v_i_5256_, v___x_5265_);
v___x_5267_ = 0;
v___x_5268_ = lean_box(v___x_5267_);
if (v_isShared_5264_ == 0)
{
lean_ctor_set(v___x_5263_, 0, v___x_5268_);
v___x_5270_ = v___x_5263_;
goto v_reusejp_5269_;
}
else
{
lean_object* v_reuseFailAlloc_5276_; 
v_reuseFailAlloc_5276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5276_, 0, v___x_5268_);
lean_ctor_set(v_reuseFailAlloc_5276_, 1, v_snd_5261_);
v___x_5270_ = v_reuseFailAlloc_5276_;
goto v_reusejp_5269_;
}
v_reusejp_5269_:
{
lean_object* v___x_5271_; size_t v___x_5272_; size_t v___x_5273_; lean_object* v___x_5274_; 
v___x_5271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5271_, 0, v_fst_5260_);
lean_ctor_set(v___x_5271_, 1, v___x_5270_);
v___x_5272_ = ((size_t)1ULL);
v___x_5273_ = lean_usize_add(v_i_5256_, v___x_5272_);
v___x_5274_ = lean_array_uset(v_bs_x27_5266_, v_i_5256_, v___x_5271_);
v_i_5256_ = v___x_5273_;
v_bs_5257_ = v___x_5274_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__6___boxed(lean_object* v_sz_5278_, lean_object* v_i_5279_, lean_object* v_bs_5280_){
_start:
{
size_t v_sz_boxed_5281_; size_t v_i_boxed_5282_; lean_object* v_res_5283_; 
v_sz_boxed_5281_ = lean_unbox_usize(v_sz_5278_);
lean_dec(v_sz_5278_);
v_i_boxed_5282_ = lean_unbox_usize(v_i_5279_);
lean_dec(v_i_5279_);
v_res_5283_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__6(v_sz_boxed_5281_, v_i_boxed_5282_, v_bs_5280_);
return v_res_5283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5(lean_object* v_declInfos_5284_, lean_object* v_k_5285_, uint8_t v_kind_5286_, lean_object* v___y_5287_, lean_object* v___y_5288_, lean_object* v___y_5289_, lean_object* v___y_5290_, lean_object* v___y_5291_, lean_object* v___y_5292_, lean_object* v___y_5293_){
_start:
{
size_t v_sz_5295_; size_t v___x_5296_; lean_object* v___x_5297_; 
v_sz_5295_ = lean_array_size(v_declInfos_5284_);
v___x_5296_ = ((size_t)0ULL);
v___x_5297_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__6(v_sz_5295_, v___x_5296_, v_declInfos_5284_);
return l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5_spec__7(v___x_5297_, v_k_5285_, v_kind_5286_, v___y_5287_, v___y_5288_, v___y_5289_, v___y_5290_, v___y_5291_, v___y_5292_, v___y_5293_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5___boxed(lean_object* v_declInfos_5300_, lean_object* v_k_5301_, lean_object* v_kind_5302_, lean_object* v___y_5303_, lean_object* v___y_5304_, lean_object* v___y_5305_, lean_object* v___y_5306_, lean_object* v___y_5307_, lean_object* v___y_5308_, lean_object* v___y_5309_, lean_object* v___y_5310_){
_start:
{
uint8_t v_kind_boxed_5311_; lean_object* v_res_5312_; 
v_kind_boxed_5311_ = lean_unbox(v_kind_5302_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5(v_declInfos_5300_, v_k_5301_, v_kind_boxed_5311_, v___y_5303_, v___y_5304_, v___y_5305_, v___y_5306_, v___y_5307_, v___y_5308_, v___y_5309_);
v_res_5312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5312_, 0, _res.v0);
}
lean_dec(v___y_5309_);
lean_dec_ref(v___y_5308_);
lean_dec(v___y_5307_);
lean_dec_ref(v___y_5306_);
lean_dec(v___y_5305_);
lean_dec_ref(v___y_5304_);
lean_dec_ref(v___y_5303_);
return v_res_5312_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0(uint8_t v_suppressElabErrors_5320_, lean_object* v_x_5321_){
_start:
{
if (lean_obj_tag(v_x_5321_) == 1)
{
lean_object* v_pre_5322_; 
v_pre_5322_ = lean_ctor_get(v_x_5321_, 0);
switch(lean_obj_tag(v_pre_5322_))
{
case 1:
{
lean_object* v_pre_5323_; 
v_pre_5323_ = lean_ctor_get(v_pre_5322_, 0);
switch(lean_obj_tag(v_pre_5323_))
{
case 0:
{
lean_object* v_str_5324_; lean_object* v_str_5325_; lean_object* v___x_5326_; uint8_t v___x_5327_; 
v_str_5324_ = lean_ctor_get(v_x_5321_, 1);
v_str_5325_ = lean_ctor_get(v_pre_5322_, 1);
v___x_5326_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__66));
v___x_5327_ = lean_string_dec_eq(v_str_5325_, v___x_5326_);
if (v___x_5327_ == 0)
{
lean_object* v___x_5328_; uint8_t v___x_5329_; 
v___x_5328_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__0));
v___x_5329_ = lean_string_dec_eq(v_str_5325_, v___x_5328_);
if (v___x_5329_ == 0)
{
return v___x_5329_;
}
else
{
lean_object* v___x_5330_; uint8_t v___x_5331_; 
v___x_5330_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__1));
v___x_5331_ = lean_string_dec_eq(v_str_5324_, v___x_5330_);
if (v___x_5331_ == 0)
{
return v___x_5331_;
}
else
{
return v_suppressElabErrors_5320_;
}
}
}
else
{
lean_object* v___x_5332_; uint8_t v___x_5333_; 
v___x_5332_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__2));
v___x_5333_ = lean_string_dec_eq(v_str_5324_, v___x_5332_);
if (v___x_5333_ == 0)
{
return v___x_5333_;
}
else
{
return v_suppressElabErrors_5320_;
}
}
}
case 1:
{
lean_object* v_pre_5334_; 
v_pre_5334_ = lean_ctor_get(v_pre_5323_, 0);
if (lean_obj_tag(v_pre_5334_) == 0)
{
lean_object* v_str_5335_; lean_object* v_str_5336_; lean_object* v_str_5337_; lean_object* v___x_5338_; uint8_t v___x_5339_; 
v_str_5335_ = lean_ctor_get(v_x_5321_, 1);
v_str_5336_ = lean_ctor_get(v_pre_5322_, 1);
v_str_5337_ = lean_ctor_get(v_pre_5323_, 1);
v___x_5338_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__3));
v___x_5339_ = lean_string_dec_eq(v_str_5337_, v___x_5338_);
if (v___x_5339_ == 0)
{
return v___x_5339_;
}
else
{
lean_object* v___x_5340_; uint8_t v___x_5341_; 
v___x_5340_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__4));
v___x_5341_ = lean_string_dec_eq(v_str_5336_, v___x_5340_);
if (v___x_5341_ == 0)
{
return v___x_5341_;
}
else
{
lean_object* v___x_5342_; uint8_t v___x_5343_; 
v___x_5342_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__5));
v___x_5343_ = lean_string_dec_eq(v_str_5335_, v___x_5342_);
if (v___x_5343_ == 0)
{
return v___x_5343_;
}
else
{
return v_suppressElabErrors_5320_;
}
}
}
}
else
{
uint8_t v___x_5344_; 
v___x_5344_ = 0;
return v___x_5344_;
}
}
default: 
{
uint8_t v___x_5345_; 
v___x_5345_ = 0;
return v___x_5345_;
}
}
}
case 0:
{
lean_object* v_str_5346_; lean_object* v___x_5347_; uint8_t v___x_5348_; 
v_str_5346_ = lean_ctor_get(v_x_5321_, 1);
v___x_5347_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___closed__6));
v___x_5348_ = lean_string_dec_eq(v_str_5346_, v___x_5347_);
if (v___x_5348_ == 0)
{
return v___x_5348_;
}
else
{
return v_suppressElabErrors_5320_;
}
}
default: 
{
uint8_t v___x_5349_; 
v___x_5349_ = 0;
return v___x_5349_;
}
}
}
else
{
uint8_t v___x_5350_; 
v___x_5350_ = 0;
return v___x_5350_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_5351_, lean_object* v_x_5352_){
_start:
{
uint8_t v_suppressElabErrors_boxed_5353_; uint8_t v_res_5354_; lean_object* v_r_5355_; 
v_suppressElabErrors_boxed_5353_ = lean_unbox(v_suppressElabErrors_5351_);
v_res_5354_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0(v_suppressElabErrors_boxed_5353_, v_x_5352_);
lean_dec(v_x_5352_);
v_r_5355_ = lean_box(v_res_5354_);
return v_r_5355_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg(lean_object* v_ref_5356_, lean_object* v_msgData_5357_, uint8_t v_severity_5358_, uint8_t v_isSilent_5359_, lean_object* v___y_5360_, lean_object* v___y_5361_, lean_object* v___y_5362_, lean_object* v___y_5363_){
_start:
{
lean_object* v___y_5366_; lean_object* v___y_5367_; lean_object* v___y_5368_; uint8_t v___y_5369_; lean_object* v___y_5370_; uint8_t v___y_5371_; lean_object* v___y_5372_; lean_object* v_toCold_5373_; lean_object* v___y_5374_; lean_object* v___y_5403_; lean_object* v___y_5404_; uint8_t v___y_5405_; lean_object* v___y_5406_; uint8_t v___y_5407_; uint8_t v___y_5408_; lean_object* v___y_5409_; lean_object* v___y_5410_; uint8_t v___y_5424_; lean_object* v___y_5425_; lean_object* v___y_5426_; uint8_t v___y_5427_; uint8_t v___y_5428_; lean_object* v___y_5429_; lean_object* v___y_5430_; uint8_t v___y_5434_; uint8_t v___y_5435_; uint8_t v___x_5445_; uint8_t v___y_5447_; uint8_t v___x_5453_; 
v___x_5445_ = 2;
v___x_5453_ = l_Lean_instBEqMessageSeverity_beq(v_severity_5358_, v___x_5445_);
if (v___x_5453_ == 0)
{
v___y_5447_ = v___x_5453_;
goto v___jp_5446_;
}
else
{
uint8_t v___x_5454_; 
lean_inc_ref(v_msgData_5357_);
v___x_5454_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_5357_);
if (v___x_5454_ == 0)
{
v___y_5447_ = v___x_5454_;
goto v___jp_5446_;
}
else
{
lean_object* v___x_5455_; uint8_t v_tag_5456_; 
lean_dec_ref(v_msgData_5357_);
v___x_5455_ = lean_box(0);
v_tag_5456_ = 0;
struct lean_results_1 _res = {v___x_5455_, v_tag_5456_};
return _res;
}
}
v___jp_5365_:
{
lean_object* v_currNamespace_5375_; lean_object* v_openDecls_5376_; lean_object* v___x_5377_; lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v_env_5381_; lean_object* v_nextMacroScope_5382_; lean_object* v_ngen_5383_; lean_object* v_auxDeclNGen_5384_; lean_object* v_traceState_5385_; lean_object* v_cache_5386_; lean_object* v_recordedDeps_5387_; lean_object* v_messages_5388_; lean_object* v_infoState_5389_; lean_object* v_snapshotTasks_5390_; lean_object* v___x_5392_; uint8_t v_isShared_5393_; uint8_t v_isSharedCheck_5401_; 
v_currNamespace_5375_ = lean_ctor_get(v_toCold_5373_, 4);
v_openDecls_5376_ = lean_ctor_get(v_toCold_5373_, 5);
lean_inc(v_openDecls_5376_);
lean_inc(v_currNamespace_5375_);
v___x_5377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5377_, 0, v_currNamespace_5375_);
lean_ctor_set(v___x_5377_, 1, v_openDecls_5376_);
v___x_5378_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_5378_, 0, v___x_5377_);
lean_ctor_set(v___x_5378_, 1, v___y_5366_);
lean_inc_ref(v___y_5372_);
lean_inc_ref(v___y_5367_);
v___x_5379_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_5379_, 0, v___y_5367_);
lean_ctor_set(v___x_5379_, 1, v___y_5368_);
lean_ctor_set(v___x_5379_, 2, v___y_5370_);
lean_ctor_set(v___x_5379_, 3, v___y_5372_);
lean_ctor_set(v___x_5379_, 4, v___x_5378_);
lean_ctor_set_uint8(v___x_5379_, sizeof(void*)*5, v___y_5371_);
lean_ctor_set_uint8(v___x_5379_, sizeof(void*)*5 + 1, v___y_5369_);
lean_ctor_set_uint8(v___x_5379_, sizeof(void*)*5 + 2, v_isSilent_5359_);
v___x_5380_ = lean_st_ref_take(v___y_5374_);
v_env_5381_ = lean_ctor_get(v___x_5380_, 0);
v_nextMacroScope_5382_ = lean_ctor_get(v___x_5380_, 1);
v_ngen_5383_ = lean_ctor_get(v___x_5380_, 2);
v_auxDeclNGen_5384_ = lean_ctor_get(v___x_5380_, 3);
v_traceState_5385_ = lean_ctor_get(v___x_5380_, 4);
v_cache_5386_ = lean_ctor_get(v___x_5380_, 5);
v_recordedDeps_5387_ = lean_ctor_get(v___x_5380_, 6);
v_messages_5388_ = lean_ctor_get(v___x_5380_, 7);
v_infoState_5389_ = lean_ctor_get(v___x_5380_, 8);
v_snapshotTasks_5390_ = lean_ctor_get(v___x_5380_, 9);
v_isSharedCheck_5401_ = !lean_is_exclusive(v___x_5380_);
if (v_isSharedCheck_5401_ == 0)
{
v___x_5392_ = v___x_5380_;
v_isShared_5393_ = v_isSharedCheck_5401_;
goto v_resetjp_5391_;
}
else
{
lean_inc(v_snapshotTasks_5390_);
lean_inc(v_infoState_5389_);
lean_inc(v_messages_5388_);
lean_inc(v_recordedDeps_5387_);
lean_inc(v_cache_5386_);
lean_inc(v_traceState_5385_);
lean_inc(v_auxDeclNGen_5384_);
lean_inc(v_ngen_5383_);
lean_inc(v_nextMacroScope_5382_);
lean_inc(v_env_5381_);
lean_dec(v___x_5380_);
v___x_5392_ = lean_box(0);
v_isShared_5393_ = v_isSharedCheck_5401_;
goto v_resetjp_5391_;
}
v_resetjp_5391_:
{
lean_object* v___x_5394_; lean_object* v___x_5395_; lean_object* v___x_5397_; 
v___x_5394_ = lean_box(0);
v___x_5395_ = l_Lean_MessageLog_add(v___x_5379_, v_messages_5388_);
if (v_isShared_5393_ == 0)
{
lean_ctor_set(v___x_5392_, 7, v___x_5395_);
v___x_5397_ = v___x_5392_;
goto v_reusejp_5396_;
}
else
{
lean_object* v_reuseFailAlloc_5400_; 
v_reuseFailAlloc_5400_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5400_, 0, v_env_5381_);
lean_ctor_set(v_reuseFailAlloc_5400_, 1, v_nextMacroScope_5382_);
lean_ctor_set(v_reuseFailAlloc_5400_, 2, v_ngen_5383_);
lean_ctor_set(v_reuseFailAlloc_5400_, 3, v_auxDeclNGen_5384_);
lean_ctor_set(v_reuseFailAlloc_5400_, 4, v_traceState_5385_);
lean_ctor_set(v_reuseFailAlloc_5400_, 5, v_cache_5386_);
lean_ctor_set(v_reuseFailAlloc_5400_, 6, v_recordedDeps_5387_);
lean_ctor_set(v_reuseFailAlloc_5400_, 7, v___x_5395_);
lean_ctor_set(v_reuseFailAlloc_5400_, 8, v_infoState_5389_);
lean_ctor_set(v_reuseFailAlloc_5400_, 9, v_snapshotTasks_5390_);
v___x_5397_ = v_reuseFailAlloc_5400_;
goto v_reusejp_5396_;
}
v_reusejp_5396_:
{
lean_object* v___x_5398_; uint8_t v_tag_5399_; 
v___x_5398_ = lean_st_ref_put(v___y_5374_, v___x_5397_);
v_tag_5399_ = 0;
struct lean_results_1 _res = {v___x_5394_, v_tag_5399_};
return _res;
}
}
}
v___jp_5402_:
{
lean_object* v_fileName_5411_; lean_object* v_fileMap_5412_; lean_object* v___x_5413_; lean_object* v___y_5414_; uint8_t v___y_5415_; lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; lean_object* v___x_5419_; 
v_fileName_5411_ = lean_ctor_get(v___y_5409_, 0);
v_fileMap_5412_ = lean_ctor_get(v___y_5409_, 1);
v___x_5413_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_5357_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0_spec__0_spec__1(v___x_5413_, v___y_5360_, v___y_5361_, v___y_5362_, v___y_5363_);
v___y_5414_ = _res.v0;
v___y_5415_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_5412_, 2);
v___x_5416_ = l_Lean_FileMap_toPosition(v_fileMap_5412_, v___y_5406_);
lean_dec(v___y_5406_);
v___x_5417_ = l_Lean_FileMap_toPosition(v_fileMap_5412_, v___y_5410_);
lean_dec(v___y_5410_);
v___x_5418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5418_, 0, v___x_5417_);
v___x_5419_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__64));
if (v___y_5405_ == 0)
{
lean_dec_ref(v___y_5403_);
v___y_5366_ = v___y_5414_;
v___y_5367_ = v_fileName_5411_;
v___y_5368_ = v___x_5416_;
v___y_5369_ = v___y_5407_;
v___y_5370_ = v___x_5418_;
v___y_5371_ = v___y_5408_;
v___y_5372_ = v___x_5419_;
v_toCold_5373_ = v___y_5404_;
v___y_5374_ = v___y_5363_;
goto v___jp_5365_;
}
else
{
uint8_t v___x_5420_; 
lean_inc(v___y_5414_);
v___x_5420_ = l_Lean_MessageData_hasTag(v___y_5403_, v___y_5414_);
if (v___x_5420_ == 0)
{
lean_object* v___x_5421_; uint8_t v_tag_5422_; 
lean_dec_ref_known(v___x_5418_, 1);
lean_dec_ref(v___x_5416_);
lean_dec(v___y_5414_);
v___x_5421_ = lean_box(0);
v_tag_5422_ = 0;
struct lean_results_1 _res = {v___x_5421_, v_tag_5422_};
return _res;
}
else
{
v___y_5366_ = v___y_5414_;
v___y_5367_ = v_fileName_5411_;
v___y_5368_ = v___x_5416_;
v___y_5369_ = v___y_5407_;
v___y_5370_ = v___x_5418_;
v___y_5371_ = v___y_5408_;
v___y_5372_ = v___x_5419_;
v_toCold_5373_ = v___y_5404_;
v___y_5374_ = v___y_5363_;
goto v___jp_5365_;
}
}
}
v___jp_5423_:
{
lean_object* v___x_5431_; 
v___x_5431_ = l_Lean_Syntax_getTailPos_x3f(v___y_5429_, v___y_5428_);
lean_dec(v___y_5429_);
if (!lean_is_scalar(v___x_5431_))
{
lean_object* v_val_5432_; 
v_val_5432_ = lean_ctor_get(v___x_5431_, 0);
lean_inc(v_val_5432_);
lean_dec_ref_known(v___x_5431_, 1);
v___y_5403_ = v___y_5425_;
v___y_5404_ = v___y_5426_;
v___y_5405_ = v___y_5424_;
v___y_5406_ = v___y_5430_;
v___y_5407_ = v___y_5427_;
v___y_5408_ = v___y_5428_;
v___y_5409_ = v___y_5426_;
v___y_5410_ = v_val_5432_;
goto v___jp_5402_;
}
else
{
lean_inc(v___y_5430_);
v___y_5403_ = v___y_5425_;
v___y_5404_ = v___y_5426_;
v___y_5405_ = v___y_5424_;
v___y_5406_ = v___y_5430_;
v___y_5407_ = v___y_5427_;
v___y_5408_ = v___y_5428_;
v___y_5409_ = v___y_5426_;
v___y_5410_ = v___y_5430_;
goto v___jp_5402_;
}
}
v___jp_5433_:
{
lean_object* v_toCold_5436_; lean_object* v_ref_5437_; uint8_t v_suppressElabErrors_5438_; lean_object* v___x_5439_; lean_object* v___f_5440_; lean_object* v_ref_5441_; lean_object* v___x_5442_; 
v_toCold_5436_ = lean_ctor_get(v___y_5362_, 0);
v_ref_5437_ = lean_ctor_get(v___y_5362_, 2);
v_suppressElabErrors_5438_ = lean_ctor_get_uint8(v___y_5362_, sizeof(void*)*3 + 2);
v___x_5439_ = lean_box(v_suppressElabErrors_5438_);
v___f_5440_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_5440_, 0, v___x_5439_);
v_ref_5441_ = l_Lean_replaceRef(v_ref_5356_, v_ref_5437_);
v___x_5442_ = l_Lean_Syntax_getPos_x3f(v_ref_5441_, v___y_5434_);
if (!lean_is_scalar(v___x_5442_))
{
lean_object* v_val_5444_; 
v_val_5444_ = lean_ctor_get(v___x_5442_, 0);
lean_inc(v_val_5444_);
lean_dec_ref_known(v___x_5442_, 1);
v___y_5424_ = v_suppressElabErrors_5438_;
v___y_5425_ = v___f_5440_;
v___y_5426_ = v_toCold_5436_;
v___y_5427_ = v___y_5435_;
v___y_5428_ = v___y_5434_;
v___y_5429_ = v_ref_5441_;
v___y_5430_ = v_val_5444_;
goto v___jp_5423_;
}
else
{
lean_object* v___x_5443_; 
v___x_5443_ = lean_unsigned_to_nat(0u);
v___y_5424_ = v_suppressElabErrors_5438_;
v___y_5425_ = v___f_5440_;
v___y_5426_ = v_toCold_5436_;
v___y_5427_ = v___y_5435_;
v___y_5428_ = v___y_5434_;
v___y_5429_ = v_ref_5441_;
v___y_5430_ = v___x_5443_;
goto v___jp_5423_;
}
}
v___jp_5446_:
{
uint8_t v___x_5448_; uint8_t v___x_5449_; 
v___x_5448_ = 1;
v___x_5449_ = l_Lean_instBEqMessageSeverity_beq(v_severity_5358_, v___x_5448_);
if (v___x_5449_ == 0)
{
v___y_5434_ = v___y_5447_;
v___y_5435_ = v_severity_5358_;
goto v___jp_5433_;
}
else
{
lean_object* v___x_5450_; lean_object* v___x_5451_; uint8_t v___x_5452_; 
v___x_5450_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5362_);
v___x_5451_ = l_Lean_warningAsError;
v___x_5452_ = l_Lean_Option_get___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__11(v___x_5450_, v___x_5451_);
lean_dec_ref(v___x_5450_);
if (v___x_5452_ == 0)
{
v___y_5434_ = v___y_5447_;
v___y_5435_ = v_severity_5358_;
goto v___jp_5433_;
}
else
{
v___y_5434_ = v___y_5447_;
v___y_5435_ = v___x_5445_;
goto v___jp_5433_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg___boxed(lean_object* v_ref_5457_, lean_object* v_msgData_5458_, lean_object* v_severity_5459_, lean_object* v_isSilent_5460_, lean_object* v___y_5461_, lean_object* v___y_5462_, lean_object* v___y_5463_, lean_object* v___y_5464_, lean_object* v___y_5465_){
_start:
{
uint8_t v_severity_boxed_5466_; uint8_t v_isSilent_boxed_5467_; lean_object* v_res_5468_; 
v_severity_boxed_5466_ = lean_unbox(v_severity_5459_);
v_isSilent_boxed_5467_ = lean_unbox(v_isSilent_5460_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg(v_ref_5457_, v_msgData_5458_, v_severity_boxed_5466_, v_isSilent_boxed_5467_, v___y_5461_, v___y_5462_, v___y_5463_, v___y_5464_);
v_res_5468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5468_, 0, _res.v0);
}
lean_dec(v___y_5464_);
lean_dec_ref(v___y_5463_);
lean_dec(v___y_5462_);
lean_dec_ref(v___y_5461_);
lean_dec(v_ref_5457_);
return v_res_5468_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12(lean_object* v_ref_5469_, lean_object* v_msgData_5470_, lean_object* v___y_5471_, lean_object* v___y_5472_, lean_object* v___y_5473_, lean_object* v___y_5474_, lean_object* v___y_5475_, lean_object* v___y_5476_, lean_object* v___y_5477_){
_start:
{
uint8_t v___x_5479_; uint8_t v___x_5480_; 
v___x_5479_ = 1;
v___x_5480_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg(v_ref_5469_, v_msgData_5470_, v___x_5479_, v___x_5480_, v___y_5474_, v___y_5475_, v___y_5476_, v___y_5477_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12___boxed(lean_object* v_ref_5483_, lean_object* v_msgData_5484_, lean_object* v___y_5485_, lean_object* v___y_5486_, lean_object* v___y_5487_, lean_object* v___y_5488_, lean_object* v___y_5489_, lean_object* v___y_5490_, lean_object* v___y_5491_, lean_object* v___y_5492_){
_start:
{
lean_object* v_res_5493_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12(v_ref_5483_, v_msgData_5484_, v___y_5485_, v___y_5486_, v___y_5487_, v___y_5488_, v___y_5489_, v___y_5490_, v___y_5491_);
v_res_5493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5493_, 0, _res.v0);
}
lean_dec(v___y_5491_);
lean_dec_ref(v___y_5490_);
lean_dec(v___y_5489_);
lean_dec_ref(v___y_5488_);
lean_dec(v___y_5487_);
lean_dec_ref(v___y_5486_);
lean_dec_ref(v___y_5485_);
lean_dec(v_ref_5483_);
return v_res_5493_;
}
}
static lean_object* _init_l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__1(void){
_start:
{
lean_object* v___x_5495_; lean_object* v___x_5496_; 
v___x_5495_ = ((lean_object*)(l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__0));
v___x_5496_ = l_Lean_stringToMessageData(v___x_5495_);
return v___x_5496_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8(lean_object* v_kw_5497_, lean_object* v_what_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_, lean_object* v___y_5502_, lean_object* v___y_5503_, lean_object* v___y_5504_, lean_object* v___y_5505_){
_start:
{
lean_object* v___x_5507_; lean_object* v___x_5508_; uint8_t v___x_5509_; 
v___x_5507_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5504_);
v___x_5508_ = l_Lean_Elab_Do_experimental_intrinsic;
v___x_5509_ = l_Lean_Option_get___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__11(v___x_5507_, v___x_5508_);
lean_dec_ref(v___x_5507_);
if (v___x_5509_ == 0)
{
lean_object* v___x_5510_; lean_object* v___x_5511_; lean_object* v___x_5512_; lean_object* v___x_5513_; 
v___x_5510_ = lean_obj_once(&l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1, &l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1_once, _init_l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders___closed__1);
v___x_5511_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5511_, 0, v___x_5510_);
lean_ctor_set(v___x_5511_, 1, v_what_5498_);
v___x_5512_ = lean_obj_once(&l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__1, &l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__1_once, _init_l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___closed__1);
v___x_5513_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5513_, 0, v___x_5511_);
lean_ctor_set(v___x_5513_, 1, v___x_5512_);
return l_Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12(v_kw_5497_, v___x_5513_, v___y_5499_, v___y_5500_, v___y_5501_, v___y_5502_, v___y_5503_, v___y_5504_, v___y_5505_);
}
else
{
lean_object* v___x_5516_; uint8_t v_tag_5517_; 
lean_dec_ref(v_what_5498_);
v___x_5516_ = lean_box(0);
v_tag_5517_ = 0;
struct lean_results_1 _res = {v___x_5516_, v_tag_5517_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8___boxed(lean_object* v_kw_5518_, lean_object* v_what_5519_, lean_object* v___y_5520_, lean_object* v___y_5521_, lean_object* v___y_5522_, lean_object* v___y_5523_, lean_object* v___y_5524_, lean_object* v___y_5525_, lean_object* v___y_5526_, lean_object* v___y_5527_){
_start:
{
lean_object* v_res_5528_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8(v_kw_5518_, v_what_5519_, v___y_5520_, v___y_5521_, v___y_5522_, v___y_5523_, v___y_5524_, v___y_5525_, v___y_5526_);
v_res_5528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5528_, 0, _res.v0);
}
lean_dec(v___y_5526_);
lean_dec_ref(v___y_5525_);
lean_dec(v___y_5524_);
lean_dec_ref(v___y_5523_);
lean_dec(v___y_5522_);
lean_dec_ref(v___y_5521_);
lean_dec_ref(v___y_5520_);
lean_dec(v_kw_5518_);
return v_res_5528_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__6(lean_object* v_as_5529_, size_t v_i_5530_, size_t v_stop_5531_, lean_object* v_b_5532_){
_start:
{
lean_object* v___y_5534_; uint8_t v___x_5538_; 
v___x_5538_ = lean_usize_dec_eq(v_i_5530_, v_stop_5531_);
if (v___x_5538_ == 0)
{
lean_object* v___x_5539_; uint8_t v_erased_5540_; 
v___x_5539_ = lean_array_uget_borrowed(v_as_5529_, v_i_5530_);
v_erased_5540_ = lean_ctor_get_uint8(v___x_5539_, sizeof(void*)*2);
if (v_erased_5540_ == 0)
{
v___y_5534_ = v_b_5532_;
goto v___jp_5533_;
}
else
{
lean_object* v___x_5541_; 
lean_inc(v___x_5539_);
v___x_5541_ = lean_array_push(v_b_5532_, v___x_5539_);
v___y_5534_ = v___x_5541_;
goto v___jp_5533_;
}
}
else
{
return v_b_5532_;
}
v___jp_5533_:
{
size_t v___x_5535_; size_t v___x_5536_; 
v___x_5535_ = ((size_t)1ULL);
v___x_5536_ = lean_usize_add(v_i_5530_, v___x_5535_);
v_i_5530_ = v___x_5536_;
v_b_5532_ = v___y_5534_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__6___boxed(lean_object* v_as_5542_, lean_object* v_i_5543_, lean_object* v_stop_5544_, lean_object* v_b_5545_){
_start:
{
size_t v_i_boxed_5546_; size_t v_stop_boxed_5547_; lean_object* v_res_5548_; 
v_i_boxed_5546_ = lean_unbox_usize(v_i_5543_);
lean_dec(v_i_5543_);
v_stop_boxed_5547_ = lean_unbox_usize(v_stop_5544_);
lean_dec(v_stop_5544_);
v_res_5548_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__6(v_as_5542_, v_i_boxed_5546_, v_stop_boxed_5547_, v_b_5545_);
lean_dec_ref(v_as_5542_);
return v_res_5548_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoFor___closed__3(void){
_start:
{
lean_object* v___x_5554_; lean_object* v___x_5555_; 
v___x_5554_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__2));
v___x_5555_ = l_Lean_stringToMessageData(v___x_5554_);
return v___x_5555_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoFor___closed__23(void){
_start:
{
lean_object* v___x_5587_; lean_object* v___x_5588_; 
v___x_5587_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__22));
v___x_5588_ = l_Lean_stringToMessageData(v___x_5587_);
return v___x_5588_;
}
}
static lean_object* _init_l_Lean_Elab_Do_elabDoFor___closed__25(void){
_start:
{
lean_object* v___x_5590_; lean_object* v___x_5591_; 
v___x_5590_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__24));
v___x_5591_ = l_Lean_stringToMessageData(v___x_5590_);
return v___x_5591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_elabDoFor(lean_object* v_stx_5592_, lean_object* v_dec_5593_, lean_object* v_a_5594_, lean_object* v_a_5595_, lean_object* v_a_5596_, lean_object* v_a_5597_, lean_object* v_a_5598_, lean_object* v_a_5599_, lean_object* v_a_5600_){
_start:
{
lean_object* v___x_5602_; uint8_t v___x_5603_; 
v___x_5602_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__1));
lean_inc(v_stx_5592_);
v___x_5603_ = l_Lean_Syntax_isOfKind(v_stx_5592_, v___x_5602_);
if (v___x_5603_ == 0)
{
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_5606_; lean_object* v___x_5607_; uint8_t v___x_5608_; 
v___x_5606_ = lean_unsigned_to_nat(1u);
v___x_5607_ = l_Lean_Syntax_getArg(v_stx_5592_, v___x_5606_);
lean_inc(v___x_5607_);
v___x_5608_ = l_Lean_Syntax_matchesNull(v___x_5607_, v___x_5606_);
if (v___x_5608_ == 0)
{
lean_dec(v___x_5607_);
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; uint8_t v___x_5614_; uint8_t v___y_5616_; lean_object* v___y_5617_; lean_object* v___y_5618_; lean_object* v___y_5619_; lean_object* v___y_5620_; lean_object* v___y_5621_; lean_object* v___y_5622_; lean_object* v___y_5623_; lean_object* v___y_5624_; lean_object* v___y_5625_; lean_object* v_forIn_5626_; lean_object* v___y_5627_; lean_object* v___y_5628_; lean_object* v___y_5629_; lean_object* v___y_5630_; lean_object* v___y_5631_; lean_object* v___y_5632_; lean_object* v___y_5633_; uint8_t v___y_5643_; lean_object* v___y_5644_; lean_object* v___y_5645_; lean_object* v___y_5646_; lean_object* v___y_5647_; lean_object* v___y_5648_; lean_object* v___y_5649_; lean_object* v___y_5650_; lean_object* v___y_5651_; lean_object* v___y_5652_; lean_object* v___y_5653_; lean_object* v___y_5654_; lean_object* v___y_5655_; lean_object* v___y_5656_; lean_object* v___y_5657_; lean_object* v___y_5658_; lean_object* v___y_5659_; lean_object* v___y_5660_; lean_object* v___y_5661_; lean_object* v___y_5662_; lean_object* v___y_5663_; lean_object* v___y_5664_; lean_object* v___y_5665_; lean_object* v___y_5666_; lean_object* v___y_5667_; lean_object* v___y_5668_; lean_object* v___y_5669_; lean_object* v___y_5670_; uint8_t v___y_5689_; lean_object* v___y_5690_; lean_object* v___y_5691_; lean_object* v___y_5692_; lean_object* v___y_5693_; lean_object* v___y_5694_; lean_object* v___y_5695_; lean_object* v___y_5696_; uint8_t v___y_5697_; lean_object* v___y_5698_; lean_object* v___y_5699_; lean_object* v___y_5700_; lean_object* v___y_5701_; lean_object* v___y_5702_; lean_object* v___y_5703_; lean_object* v___y_5704_; lean_object* v___y_5705_; lean_object* v___y_5706_; lean_object* v___y_5707_; lean_object* v___y_5708_; lean_object* v___y_5709_; lean_object* v___y_5710_; lean_object* v___y_5711_; lean_object* v___y_5712_; lean_object* v___y_5713_; lean_object* v___y_5714_; lean_object* v___y_5715_; lean_object* v___y_5716_; uint8_t v___y_5727_; lean_object* v___y_5728_; lean_object* v___y_5729_; lean_object* v___y_5730_; lean_object* v___y_5731_; lean_object* v___y_5732_; lean_object* v___y_5733_; lean_object* v___y_5734_; uint8_t v___y_5735_; lean_object* v___y_5736_; lean_object* v___y_5737_; lean_object* v___y_5738_; lean_object* v___y_5739_; lean_object* v___y_5740_; lean_object* v___y_5741_; lean_object* v___y_5742_; lean_object* v___y_5743_; lean_object* v___y_5744_; lean_object* v___y_5745_; lean_object* v___y_5746_; lean_object* v___y_5747_; lean_object* v___y_5748_; lean_object* v___y_5749_; lean_object* v___y_5750_; lean_object* v___y_5751_; lean_object* v___y_5752_; lean_object* v___y_5753_; lean_object* v___y_5754_; lean_object* v___y_5755_; uint8_t v___y_5761_; lean_object* v___y_5762_; lean_object* v___y_5763_; lean_object* v___y_5764_; lean_object* v___y_5765_; lean_object* v___y_5766_; lean_object* v___y_5767_; lean_object* v___y_5768_; uint8_t v___y_5769_; lean_object* v___y_5770_; lean_object* v___y_5771_; lean_object* v___y_5772_; lean_object* v___y_5773_; lean_object* v___y_5774_; lean_object* v___y_5775_; lean_object* v___y_5776_; lean_object* v___y_5777_; lean_object* v___y_5778_; lean_object* v___y_5779_; lean_object* v___y_5780_; lean_object* v___y_5781_; lean_object* v___y_5782_; lean_object* v___y_5783_; lean_object* v___y_5784_; lean_object* v___y_5785_; lean_object* v___y_5786_; lean_object* v___y_5787_; lean_object* v___y_5788_; lean_object* v___y_5789_; lean_object* v___y_5790_; 
v___x_5611_ = lean_unsigned_to_nat(0u);
v___x_5612_ = l_Lean_Syntax_getArg(v___x_5607_, v___x_5611_);
lean_dec(v___x_5607_);
v___x_5613_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___closed__4));
lean_inc(v___x_5612_);
v___x_5614_ = l_Lean_Syntax_isOfKind(v___x_5612_, v___x_5613_);
if (v___x_5614_ == 0)
{
lean_dec(v___x_5612_);
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_5797_; uint8_t v___y_5799_; lean_object* v___y_5800_; lean_object* v___y_5801_; lean_object* v___y_5802_; lean_object* v___y_5803_; lean_object* v___y_5804_; lean_object* v___y_5805_; lean_object* v___y_5806_; lean_object* v___y_5807_; lean_object* v___y_5808_; lean_object* v___y_5809_; lean_object* v___y_5810_; lean_object* v___y_5811_; lean_object* v___y_5812_; lean_object* v___y_5813_; lean_object* v___y_5814_; lean_object* v___y_5815_; lean_object* v___y_5816_; lean_object* v___y_5817_; uint8_t v___y_5818_; lean_object* v___y_5819_; lean_object* v___y_5820_; lean_object* v___y_5821_; lean_object* v___y_5822_; lean_object* v___y_5823_; lean_object* v___y_5824_; lean_object* v___y_5825_; lean_object* v___y_5826_; lean_object* v___y_5827_; lean_object* v___y_5828_; lean_object* v___y_5829_; lean_object* v_fst_5830_; lean_object* v_snd_5831_; lean_object* v___y_5832_; lean_object* v___y_5833_; lean_object* v___y_5834_; lean_object* v___y_5835_; lean_object* v___y_5836_; lean_object* v___y_5837_; lean_object* v___y_5838_; uint8_t v___y_5856_; lean_object* v___y_5857_; lean_object* v___y_5858_; lean_object* v___y_5859_; lean_object* v___y_5860_; lean_object* v___y_5861_; lean_object* v___y_5862_; lean_object* v___y_5863_; lean_object* v___y_5864_; lean_object* v___y_5865_; lean_object* v___y_5866_; lean_object* v___y_5867_; lean_object* v___y_5868_; lean_object* v___y_5869_; uint8_t v___y_5870_; lean_object* v___y_5871_; lean_object* v___y_5872_; lean_object* v___y_5873_; lean_object* v___y_5874_; lean_object* v___y_5875_; lean_object* v___y_5876_; lean_object* v___y_5877_; lean_object* v___y_5878_; lean_object* v___y_5879_; lean_object* v___y_5880_; lean_object* v___y_5881_; lean_object* v___y_5882_; lean_object* v___y_5883_; lean_object* v___y_5884_; lean_object* v___y_5885_; lean_object* v___y_5886_; lean_object* v___y_5887_; lean_object* v___y_5888_; lean_object* v___y_5889_; lean_object* v___y_5890_; lean_object* v___y_5891_; lean_object* v___y_5962_; lean_object* v___y_5963_; lean_object* v___y_5964_; lean_object* v___y_5965_; lean_object* v___y_5966_; lean_object* v___y_5967_; lean_object* v___y_5968_; lean_object* v___y_5969_; lean_object* v___y_5970_; lean_object* v___y_5971_; lean_object* v___y_5972_; lean_object* v___y_5973_; lean_object* v___y_5974_; lean_object* v___y_5975_; uint8_t v___y_5976_; lean_object* v___y_5977_; lean_object* v___y_5978_; lean_object* v___y_5979_; lean_object* v___y_5980_; lean_object* v___y_5981_; lean_object* v___y_5982_; lean_object* v___y_5983_; lean_object* v___y_5984_; lean_object* v___y_5985_; lean_object* v___y_5986_; lean_object* v___y_5987_; lean_object* v___y_5988_; lean_object* v___y_5989_; lean_object* v___y_5990_; lean_object* v___y_5991_; lean_object* v___y_5992_; lean_object* v___y_5993_; lean_object* v___y_5994_; lean_object* v___y_5995_; lean_object* v___y_5996_; lean_object* v___y_6010_; lean_object* v___y_6011_; lean_object* v___y_6012_; lean_object* v___y_6013_; lean_object* v___y_6014_; lean_object* v___y_6015_; lean_object* v___y_6016_; lean_object* v___y_6017_; lean_object* v___y_6018_; lean_object* v___y_6019_; lean_object* v___y_6020_; lean_object* v___y_6021_; lean_object* v___y_6022_; lean_object* v___y_6023_; lean_object* v___y_6024_; lean_object* v___y_6025_; lean_object* v___y_6026_; lean_object* v___y_6027_; lean_object* v___y_6028_; lean_object* v_tk_6076_; lean_object* v___y_6078_; lean_object* v___y_6079_; lean_object* v___y_6080_; lean_object* v___y_6081_; lean_object* v___y_6082_; lean_object* v___y_6083_; lean_object* v___y_6084_; lean_object* v___y_6085_; lean_object* v___y_6086_; lean_object* v___y_6087_; lean_object* v___y_6088_; lean_object* v___y_6089_; lean_object* v___y_6090_; lean_object* v___y_6091_; lean_object* v___y_6092_; lean_object* v___y_6093_; lean_object* v___y_6094_; lean_object* v___y_6103_; lean_object* v___y_6104_; lean_object* v___y_6105_; lean_object* v___y_6106_; lean_object* v___y_6107_; lean_object* v___y_6108_; lean_object* v___y_6109_; lean_object* v___y_6110_; lean_object* v___y_6111_; lean_object* v___y_6112_; lean_object* v___y_6113_; lean_object* v___y_6114_; lean_object* v___y_6115_; lean_object* v___y_6116_; lean_object* v___y_6117_; lean_object* v___y_6118_; lean_object* v___y_6126_; lean_object* v___y_6127_; lean_object* v___y_6128_; lean_object* v___y_6129_; lean_object* v___y_6130_; lean_object* v___y_6131_; lean_object* v___y_6132_; lean_object* v_dec_x3f_6133_; lean_object* v___y_6134_; lean_object* v___y_6135_; lean_object* v___y_6136_; lean_object* v___y_6137_; lean_object* v___y_6138_; lean_object* v___y_6139_; lean_object* v___y_6140_; lean_object* v___y_6150_; lean_object* v___y_6151_; lean_object* v___y_6152_; lean_object* v___y_6153_; lean_object* v___y_6154_; lean_object* v___y_6155_; lean_object* v___y_6156_; lean_object* v_inv_x3f_6157_; lean_object* v___y_6158_; lean_object* v___y_6159_; lean_object* v___y_6160_; lean_object* v___y_6161_; lean_object* v___y_6162_; lean_object* v___y_6163_; lean_object* v___y_6164_; lean_object* v_h_x3f_6178_; lean_object* v___y_6179_; lean_object* v___y_6180_; lean_object* v___y_6181_; lean_object* v___y_6182_; lean_object* v___y_6183_; lean_object* v___y_6184_; lean_object* v___y_6185_; lean_object* v___x_6206_; uint8_t v___x_6207_; 
v___x_5797_ = l_Lean_instInhabitedExpr;
v_tk_6076_ = l_Lean_Syntax_getArg(v_stx_5592_, v___x_5611_);
v___x_6206_ = l_Lean_Syntax_getArg(v___x_5612_, v___x_5611_);
v___x_6207_ = l_Lean_Syntax_isNone(v___x_6206_);
if (v___x_6207_ == 0)
{
lean_object* v___x_6208_; uint8_t v___x_6209_; 
v___x_6208_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_6206_);
v___x_6209_ = l_Lean_Syntax_matchesNull(v___x_6206_, v___x_6208_);
if (v___x_6209_ == 0)
{
lean_dec(v___x_6206_);
lean_dec(v_tk_6076_);
lean_dec(v___x_5612_);
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v_h_x3f_6212_; lean_object* v___x_6213_; 
v_h_x3f_6212_ = l_Lean_Syntax_getArg(v___x_6206_, v___x_5611_);
lean_dec(v___x_6206_);
v___x_6213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6213_, 0, v_h_x3f_6212_);
v_h_x3f_6178_ = v___x_6213_;
v___y_6179_ = v_a_5594_;
v___y_6180_ = v_a_5595_;
v___y_6181_ = v_a_5596_;
v___y_6182_ = v_a_5597_;
v___y_6183_ = v_a_5598_;
v___y_6184_ = v_a_5599_;
v___y_6185_ = v_a_5600_;
goto v___jp_6177_;
}
}
else
{
lean_object* v___x_6214_; 
lean_dec(v___x_6206_);
v___x_6214_ = lean_box(0);
v_h_x3f_6178_ = v___x_6214_;
v___y_6179_ = v_a_5594_;
v___y_6180_ = v_a_5595_;
v___y_6181_ = v_a_5596_;
v___y_6182_ = v_a_5597_;
v___y_6183_ = v_a_5598_;
v___y_6184_ = v_a_5599_;
v___y_6185_ = v_a_5600_;
goto v___jp_6177_;
}
v___jp_5798_:
{
lean_object* v___x_5839_; lean_object* v___y_5840_; uint8_t v___y_5841_; 
v___x_5839_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Do_expandDoFor_spec__0___redArg___lam__1___closed__17));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_5839_, v___y_5837_, v___y_5838_);
v___y_5840_ = _res.v0;
v___y_5841_ = _res.v1;
}
if (v___y_5841_ == 0)
{
lean_object* v___x_5842_; lean_object* v___f_5843_; 
v___x_5842_ = lean_box(v___x_5614_);
lean_inc(v___y_5840_);
lean_inc(v___y_5805_);
lean_inc_ref(v___y_5811_);
lean_inc(v___y_5801_);
lean_inc_ref(v___y_5815_);
lean_inc_ref(v___y_5803_);
v___f_5843_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__10___boxed), 24, 15);
lean_closure_set(v___f_5843_, 0, v___y_5803_);
lean_closure_set(v___f_5843_, 1, v___y_5815_);
lean_closure_set(v___f_5843_, 2, v___y_5801_);
lean_closure_set(v___f_5843_, 3, v___y_5811_);
lean_closure_set(v___f_5843_, 4, v___y_5806_);
lean_closure_set(v___f_5843_, 5, v___y_5812_);
lean_closure_set(v___f_5843_, 6, v___y_5804_);
lean_closure_set(v___f_5843_, 7, v___x_5842_);
lean_closure_set(v___f_5843_, 8, v___y_5805_);
lean_closure_set(v___f_5843_, 9, v___y_5840_);
lean_closure_set(v___f_5843_, 10, v___x_5797_);
lean_closure_set(v___f_5843_, 11, v___x_5611_);
lean_closure_set(v___f_5843_, 12, v___y_5817_);
lean_closure_set(v___f_5843_, 13, v___y_5809_);
lean_closure_set(v___f_5843_, 14, v___x_5606_);
if (lean_obj_tag(v___y_5825_) == 1)
{
if (lean_obj_tag(v_snd_5831_) == 1)
{
lean_object* v_val_5844_; lean_object* v_val_5845_; lean_object* v___f_5846_; lean_object* v___x_5847_; lean_object* v___x_5848_; lean_object* v___x_5849_; lean_object* v___x_5850_; lean_object* v___x_5851_; lean_object* v___x_5852_; lean_object* v___x_5853_; 
lean_dec_ref(v___y_5822_);
v_val_5844_ = lean_ctor_get(v___y_5825_, 0);
v_val_5845_ = lean_ctor_get(v_snd_5831_, 0);
lean_inc(v_val_5845_);
lean_dec_ref_known(v_snd_5831_, 1);
v___f_5846_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__11___boxed), 17, 8);
lean_closure_set(v___f_5846_, 0, v___y_5813_);
lean_closure_set(v___f_5846_, 1, v___y_5802_);
lean_closure_set(v___f_5846_, 2, v___x_5797_);
lean_closure_set(v___f_5846_, 3, v___x_5611_);
lean_closure_set(v___f_5846_, 4, v___y_5816_);
lean_closure_set(v___f_5846_, 5, v___y_5808_);
lean_closure_set(v___f_5846_, 6, v_val_5845_);
lean_closure_set(v___f_5846_, 7, v___y_5810_);
v___x_5847_ = l_Lean_TSyntax_getId(v___y_5829_);
lean_dec(v___y_5829_);
v___x_5848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5848_, 0, v___x_5847_);
lean_ctor_set(v___x_5848_, 1, v___y_5821_);
v___x_5849_ = l_Lean_TSyntax_getId(v_val_5844_);
v___x_5850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5850_, 0, v___x_5849_);
lean_ctor_set(v___x_5850_, 1, v___f_5846_);
v___x_5851_ = lean_mk_empty_array_with_capacity(v___y_5820_);
v___x_5852_ = lean_array_push(v___x_5851_, v___x_5848_);
v___x_5853_ = lean_array_push(v___x_5852_, v___x_5850_);
lean_inc_ref(v___y_5811_);
v___y_5727_ = v___y_5799_;
v___y_5728_ = v___y_5800_;
v___y_5729_ = v___y_5801_;
v___y_5730_ = v___y_5811_;
v___y_5731_ = v___y_5803_;
v___y_5732_ = v___y_5814_;
v___y_5733_ = v___y_5815_;
v___y_5734_ = v___y_5805_;
v___y_5735_ = v___y_5818_;
v___y_5736_ = v___f_5843_;
v___y_5737_ = v___y_5819_;
v___y_5738_ = v___y_5833_;
v___y_5739_ = v___y_5834_;
v___y_5740_ = v___y_5838_;
v___y_5741_ = v___y_5832_;
v___y_5742_ = v___y_5840_;
v___y_5743_ = v___y_5836_;
v___y_5744_ = v_fst_5830_;
v___y_5745_ = v___y_5807_;
v___y_5746_ = v___y_5823_;
v___y_5747_ = v___y_5824_;
v___y_5748_ = v___y_5825_;
v___y_5749_ = v___y_5826_;
v___y_5750_ = v___y_5811_;
v___y_5751_ = v___y_5827_;
v___y_5752_ = v___y_5837_;
v___y_5753_ = v___y_5835_;
v___y_5754_ = v___y_5828_;
v___y_5755_ = v___x_5853_;
goto v___jp_5726_;
}
else
{
lean_dec(v_snd_5831_);
lean_dec_ref(v___y_5821_);
lean_dec_ref(v___y_5816_);
lean_dec(v___y_5813_);
lean_dec_ref(v___y_5810_);
lean_dec_ref(v___y_5808_);
lean_dec(v___y_5802_);
lean_inc_ref(v___y_5811_);
v___y_5761_ = v___y_5799_;
v___y_5762_ = v___y_5800_;
v___y_5763_ = v___y_5801_;
v___y_5764_ = v___y_5803_;
v___y_5765_ = v___y_5811_;
v___y_5766_ = v___y_5814_;
v___y_5767_ = v___y_5805_;
v___y_5768_ = v___y_5815_;
v___y_5769_ = v___y_5818_;
v___y_5770_ = v___f_5843_;
v___y_5771_ = v___y_5819_;
v___y_5772_ = v___y_5833_;
v___y_5773_ = v___y_5834_;
v___y_5774_ = v___y_5838_;
v___y_5775_ = v___y_5832_;
v___y_5776_ = v___y_5840_;
v___y_5777_ = v___y_5836_;
v___y_5778_ = v___y_5822_;
v___y_5779_ = v_fst_5830_;
v___y_5780_ = v___y_5823_;
v___y_5781_ = v___y_5807_;
v___y_5782_ = v___y_5824_;
v___y_5783_ = v___y_5825_;
v___y_5784_ = v___y_5811_;
v___y_5785_ = v___y_5826_;
v___y_5786_ = v___y_5827_;
v___y_5787_ = v___y_5837_;
v___y_5788_ = v___y_5835_;
v___y_5789_ = v___y_5828_;
v___y_5790_ = v___y_5829_;
goto v___jp_5760_;
}
}
else
{
lean_dec(v_snd_5831_);
lean_dec_ref(v___y_5821_);
lean_dec_ref(v___y_5816_);
lean_dec(v___y_5813_);
lean_dec_ref(v___y_5810_);
lean_dec_ref(v___y_5808_);
lean_dec(v___y_5802_);
lean_inc_ref(v___y_5811_);
v___y_5761_ = v___y_5799_;
v___y_5762_ = v___y_5800_;
v___y_5763_ = v___y_5801_;
v___y_5764_ = v___y_5803_;
v___y_5765_ = v___y_5811_;
v___y_5766_ = v___y_5814_;
v___y_5767_ = v___y_5805_;
v___y_5768_ = v___y_5815_;
v___y_5769_ = v___y_5818_;
v___y_5770_ = v___f_5843_;
v___y_5771_ = v___y_5819_;
v___y_5772_ = v___y_5833_;
v___y_5773_ = v___y_5834_;
v___y_5774_ = v___y_5838_;
v___y_5775_ = v___y_5832_;
v___y_5776_ = v___y_5840_;
v___y_5777_ = v___y_5836_;
v___y_5778_ = v___y_5822_;
v___y_5779_ = v_fst_5830_;
v___y_5780_ = v___y_5823_;
v___y_5781_ = v___y_5807_;
v___y_5782_ = v___y_5824_;
v___y_5783_ = v___y_5825_;
v___y_5784_ = v___y_5811_;
v___y_5785_ = v___y_5826_;
v___y_5786_ = v___y_5827_;
v___y_5787_ = v___y_5837_;
v___y_5788_ = v___y_5835_;
v___y_5789_ = v___y_5828_;
v___y_5790_ = v___y_5829_;
goto v___jp_5760_;
}
}
else
{
uint8_t v_tag_5854_; 
lean_dec(v_snd_5831_);
lean_dec_ref(v_fst_5830_);
lean_dec(v___y_5829_);
lean_dec_ref(v___y_5828_);
lean_dec(v___y_5827_);
lean_dec_ref(v___y_5826_);
lean_dec(v___y_5825_);
lean_dec_ref(v___y_5824_);
lean_dec(v___y_5823_);
lean_dec_ref(v___y_5822_);
lean_dec_ref(v___y_5821_);
lean_dec_ref(v___y_5819_);
lean_dec(v___y_5817_);
lean_dec_ref(v___y_5816_);
lean_dec_ref(v___y_5815_);
lean_dec(v___y_5813_);
lean_dec(v___y_5812_);
lean_dec_ref(v___y_5811_);
lean_dec_ref(v___y_5810_);
lean_dec(v___y_5809_);
lean_dec_ref(v___y_5808_);
lean_dec_ref(v___y_5807_);
lean_dec_ref(v___y_5806_);
lean_dec(v___y_5805_);
lean_dec(v___y_5804_);
lean_dec_ref(v___y_5803_);
lean_dec(v___y_5802_);
lean_dec(v___y_5801_);
lean_dec_ref(v___y_5800_);
v_tag_5854_ = 1;
struct lean_results_1 _res = {v___y_5840_, v_tag_5854_};
return _res;
}
}
v___jp_5855_:
{
lean_object* v___x_5892_; lean_object* v___x_5893_; 
v___x_5892_ = lean_box(0);
lean_inc_ref(v___y_5861_);
lean_inc(v___y_5885_);
lean_inc_ref(v___y_5880_);
lean_inc(v___y_5888_);
lean_inc_ref(v___y_5886_);
lean_inc(v___y_5876_);
lean_inc_ref(v___y_5873_);
v___x_5893_ = lean_apply_8(v___y_5861_, v___x_5892_, v___y_5873_, v___y_5876_, v___y_5886_, v___y_5888_, v___y_5880_, v___y_5885_, lean_box(0));
if (lean_ptr_tag(v___x_5893_) == 0)
{
lean_object* v_a_5894_; lean_object* v___x_5896_; uint8_t v_isShared_5897_; uint8_t v_isSharedCheck_5958_; 
v_a_5894_ = lean_ctor_get(v___x_5893_, 0);
v_isSharedCheck_5958_ = !lean_is_exclusive(v___x_5893_);
if (v_isSharedCheck_5958_ == 0)
{
v___x_5896_ = v___x_5893_;
v_isShared_5897_ = v_isSharedCheck_5958_;
goto v_resetjp_5895_;
}
else
{
lean_inc(v_a_5894_);
lean_dec(v___x_5893_);
v___x_5896_ = lean_box(0);
v_isShared_5897_ = v_isSharedCheck_5958_;
goto v_resetjp_5895_;
}
v_resetjp_5895_:
{
lean_object* v_m_5898_; lean_object* v_u_5899_; lean_object* v_v_5900_; lean_object* v___y_5901_; uint8_t v___y_5902_; 
v_m_5898_ = lean_ctor_get(v___y_5878_, 0);
v_u_5899_ = lean_ctor_get(v___y_5878_, 1);
v_v_5900_ = lean_ctor_get(v___y_5878_, 2);
lean_inc(v_u_5899_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProdMkN(v_a_5894_, v_u_5899_, v___y_5886_, v___y_5888_, v___y_5880_, v___y_5885_);
v___y_5901_ = _res.v0;
v___y_5902_ = _res.v1;
}
if (v___y_5902_ == 0)
{
if (!lean_is_scalar(v___y_5874_))
{
lean_object* v_fst_5924_; lean_object* v_snd_5925_; lean_object* v___x_5927_; uint8_t v_isShared_5928_; uint8_t v_isSharedCheck_5956_; 
v_fst_5924_ = lean_ctor_get(v___y_5901_, 0);
v_snd_5925_ = lean_ctor_get(v___y_5901_, 1);
v_isSharedCheck_5956_ = !lean_is_exclusive(v___y_5901_);
if (v_isSharedCheck_5956_ == 0)
{
v___x_5927_ = v___y_5901_;
v_isShared_5928_ = v_isSharedCheck_5956_;
goto v_resetjp_5926_;
}
else
{
lean_inc(v_snd_5925_);
lean_inc(v_fst_5924_);
lean_dec(v___y_5901_);
v___x_5927_ = lean_box(0);
v_isShared_5928_ = v_isSharedCheck_5956_;
goto v_resetjp_5926_;
}
v_resetjp_5926_:
{
lean_object* v___x_5929_; lean_object* v___x_5930_; lean_object* v___x_5932_; 
v___x_5929_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__9));
v___x_5930_ = lean_box(0);
lean_inc(v___y_5877_);
if (v_isShared_5928_ == 0)
{
lean_ctor_set_tag(v___x_5927_, 1);
lean_ctor_set(v___x_5927_, 1, v___x_5930_);
lean_ctor_set(v___x_5927_, 0, v___y_5877_);
v___x_5932_ = v___x_5927_;
goto v_reusejp_5931_;
}
else
{
lean_object* v_reuseFailAlloc_5955_; 
v_reuseFailAlloc_5955_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5955_, 0, v___y_5877_);
lean_ctor_set(v_reuseFailAlloc_5955_, 1, v___x_5930_);
v___x_5932_ = v_reuseFailAlloc_5955_;
goto v_reusejp_5931_;
}
v_reusejp_5931_:
{
lean_object* v___x_5933_; lean_object* v___x_5934_; lean_object* v___x_5935_; lean_object* v___x_5937_; 
lean_inc(v___y_5869_);
v___x_5933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5933_, 0, v___y_5869_);
lean_ctor_set(v___x_5933_, 1, v___x_5932_);
v___x_5934_ = l_Lean_mkConst(v___x_5929_, v___x_5933_);
lean_inc_ref(v___y_5884_);
lean_inc_ref(v___y_5889_);
v___x_5935_ = l_Lean_mkAppB(v___x_5934_, v___y_5889_, v___y_5884_);
if (v_isShared_5897_ == 0)
{
lean_ctor_set_tag(v___x_5896_, 1);
lean_ctor_set(v___x_5896_, 0, v___x_5935_);
v___x_5937_ = v___x_5896_;
goto v_reusejp_5936_;
}
else
{
lean_object* v_reuseFailAlloc_5954_; 
v_reuseFailAlloc_5954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5954_, 0, v___x_5935_);
v___x_5937_ = v_reuseFailAlloc_5954_;
goto v_reusejp_5936_;
}
v_reusejp_5936_:
{
lean_object* v___x_5938_; lean_object* v___y_5939_; uint8_t v___y_5940_; 
v___x_5938_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__11));
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_5937_, v___y_5870_, v___x_5938_, v___y_5886_, v___y_5888_, v___y_5880_, v___y_5885_);
v___y_5939_ = _res.v0;
v___y_5940_ = _res.v1;
}
if (v___y_5940_ == 0)
{
lean_object* v___x_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___x_5947_; lean_object* v___y_5948_; uint8_t v___y_5949_; 
v___x_5941_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__13));
lean_inc(v_v_5900_);
v___x_5942_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5942_, 0, v_v_5900_);
lean_ctor_set(v___x_5942_, 1, v___x_5930_);
lean_inc(v_u_5899_);
v___x_5943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5943_, 0, v_u_5899_);
lean_ctor_set(v___x_5943_, 1, v___x_5942_);
v___x_5944_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5944_, 0, v___y_5869_);
lean_ctor_set(v___x_5944_, 1, v___x_5943_);
v___x_5945_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5945_, 0, v___y_5877_);
lean_ctor_set(v___x_5945_, 1, v___x_5944_);
lean_inc_ref(v___x_5945_);
v___x_5946_ = l_Lean_mkConst(v___x_5941_, v___x_5945_);
lean_inc(v___y_5939_);
lean_inc_ref(v___y_5889_);
lean_inc_ref(v___y_5884_);
lean_inc_ref(v_m_5898_);
v___x_5947_ = l_Lean_mkApp4(v___x_5946_, v_m_5898_, v___y_5884_, v___y_5889_, v___y_5939_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkInstMVar(v___x_5947_, v___x_5892_, v___y_5873_, v___y_5876_, v___y_5886_, v___y_5888_, v___y_5880_, v___y_5885_);
v___y_5948_ = _res.v0;
v___y_5949_ = _res.v1;
}
if (v___y_5949_ == 0)
{
lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; 
v___x_5950_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__15));
v___x_5951_ = l_Lean_mkConst(v___x_5950_, v___x_5945_);
lean_inc(v_fst_5924_);
lean_inc_ref(v___y_5875_);
lean_inc(v_snd_5925_);
lean_inc(v___y_5939_);
lean_inc_ref(v___y_5889_);
lean_inc_ref(v___y_5884_);
lean_inc_ref(v_m_5898_);
v___x_5952_ = l_Lean_mkApp8(v___x_5951_, v_m_5898_, v___y_5884_, v___y_5889_, v___y_5939_, v___y_5948_, v_snd_5925_, v___y_5875_, v_fst_5924_);
v___x_5953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5953_, 0, v___y_5939_);
lean_inc(v_u_5899_);
v___y_5799_ = v___y_5856_;
v___y_5800_ = v___y_5857_;
v___y_5801_ = v_u_5899_;
v___y_5802_ = v___y_5858_;
v___y_5803_ = v___y_5859_;
v___y_5804_ = v___y_5860_;
v___y_5805_ = v___y_5891_;
v___y_5806_ = v___y_5861_;
v___y_5807_ = v_fst_5924_;
v___y_5808_ = v___y_5862_;
v___y_5809_ = v___y_5863_;
v___y_5810_ = v___y_5864_;
v___y_5811_ = v_snd_5925_;
v___y_5812_ = v___x_5892_;
v___y_5813_ = v___y_5865_;
v___y_5814_ = v_v_5900_;
v___y_5815_ = v___y_5866_;
v___y_5816_ = v___y_5867_;
v___y_5817_ = v___y_5868_;
v___y_5818_ = v___y_5856_;
v___y_5819_ = v___y_5879_;
v___y_5820_ = v___y_5881_;
v___y_5821_ = v___y_5883_;
v___y_5822_ = v___y_5871_;
v___y_5823_ = v___y_5872_;
v___y_5824_ = v___y_5884_;
v___y_5825_ = v___y_5874_;
v___y_5826_ = v___y_5875_;
v___y_5827_ = v___y_5887_;
v___y_5828_ = v___y_5889_;
v___y_5829_ = v___y_5890_;
v_fst_5830_ = v___x_5952_;
v_snd_5831_ = v___x_5953_;
v___y_5832_ = v___y_5882_;
v___y_5833_ = v___y_5873_;
v___y_5834_ = v___y_5876_;
v___y_5835_ = v___y_5886_;
v___y_5836_ = v___y_5888_;
v___y_5837_ = v___y_5880_;
v___y_5838_ = v___y_5885_;
goto v___jp_5798_;
}
else
{
lean_dec_ref_known(v___x_5945_, 2);
lean_dec(v___y_5939_);
lean_dec(v_snd_5925_);
lean_dec_ref_known(v___y_5874_, 1);
lean_dec(v_fst_5924_);
lean_dec(v___y_5891_);
lean_dec(v___y_5890_);
lean_dec_ref(v___y_5889_);
lean_dec(v___y_5887_);
lean_dec_ref(v___y_5884_);
lean_dec_ref(v___y_5883_);
lean_dec_ref(v___y_5879_);
lean_dec_ref(v___y_5875_);
lean_dec(v___y_5872_);
lean_dec_ref(v___y_5871_);
lean_dec(v___y_5868_);
lean_dec_ref(v___y_5867_);
lean_dec_ref(v___y_5866_);
lean_dec(v___y_5865_);
lean_dec_ref(v___y_5864_);
lean_dec(v___y_5863_);
lean_dec_ref(v___y_5862_);
lean_dec_ref(v___y_5861_);
lean_dec(v___y_5860_);
lean_dec_ref(v___y_5859_);
lean_dec(v___y_5858_);
lean_dec_ref(v___y_5857_);
struct lean_results_1 _res = {v___y_5948_, v___y_5949_};
return _res;
}
}
else
{
lean_dec(v_snd_5925_);
lean_dec(v_fst_5924_);
lean_dec_ref_known(v___y_5874_, 1);
lean_dec(v___y_5891_);
lean_dec(v___y_5890_);
lean_dec_ref(v___y_5889_);
lean_dec(v___y_5887_);
lean_dec_ref(v___y_5884_);
lean_dec_ref(v___y_5883_);
lean_dec_ref(v___y_5879_);
lean_dec(v___y_5877_);
lean_dec_ref(v___y_5875_);
lean_dec(v___y_5872_);
lean_dec_ref(v___y_5871_);
lean_dec(v___y_5869_);
lean_dec(v___y_5868_);
lean_dec_ref(v___y_5867_);
lean_dec_ref(v___y_5866_);
lean_dec(v___y_5865_);
lean_dec_ref(v___y_5864_);
lean_dec(v___y_5863_);
lean_dec_ref(v___y_5862_);
lean_dec_ref(v___y_5861_);
lean_dec(v___y_5860_);
lean_dec_ref(v___y_5859_);
lean_dec(v___y_5858_);
lean_dec_ref(v___y_5857_);
struct lean_results_1 _res = {v___y_5939_, v___y_5940_};
return _res;
}
}
}
}
}
else
{
lean_object* v_fst_5903_; lean_object* v_snd_5904_; lean_object* v___x_5906_; uint8_t v_isShared_5907_; uint8_t v_isSharedCheck_5923_; 
lean_del_object(v___x_5896_);
v_fst_5903_ = lean_ctor_get(v___y_5901_, 0);
v_snd_5904_ = lean_ctor_get(v___y_5901_, 1);
v_isSharedCheck_5923_ = !lean_is_exclusive(v___y_5901_);
if (v_isSharedCheck_5923_ == 0)
{
v___x_5906_ = v___y_5901_;
v_isShared_5907_ = v_isSharedCheck_5923_;
goto v_resetjp_5905_;
}
else
{
lean_inc(v_snd_5904_);
lean_inc(v_fst_5903_);
lean_dec(v___y_5901_);
v___x_5906_ = lean_box(0);
v_isShared_5907_ = v_isSharedCheck_5923_;
goto v_resetjp_5905_;
}
v_resetjp_5905_:
{
lean_object* v___x_5908_; lean_object* v___x_5909_; lean_object* v___x_5911_; 
v___x_5908_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__6));
v___x_5909_ = lean_box(0);
lean_inc(v_v_5900_);
if (v_isShared_5907_ == 0)
{
lean_ctor_set_tag(v___x_5906_, 1);
lean_ctor_set(v___x_5906_, 1, v___x_5909_);
lean_ctor_set(v___x_5906_, 0, v_v_5900_);
v___x_5911_ = v___x_5906_;
goto v_reusejp_5910_;
}
else
{
lean_object* v_reuseFailAlloc_5922_; 
v_reuseFailAlloc_5922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5922_, 0, v_v_5900_);
lean_ctor_set(v_reuseFailAlloc_5922_, 1, v___x_5909_);
v___x_5911_ = v_reuseFailAlloc_5922_;
goto v_reusejp_5910_;
}
v_reusejp_5910_:
{
lean_object* v___x_5912_; lean_object* v___x_5913_; lean_object* v___x_5914_; lean_object* v___x_5915_; lean_object* v___x_5916_; lean_object* v___y_5917_; uint8_t v___y_5918_; 
lean_inc(v_u_5899_);
v___x_5912_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5912_, 0, v_u_5899_);
lean_ctor_set(v___x_5912_, 1, v___x_5911_);
v___x_5913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5913_, 0, v___y_5869_);
lean_ctor_set(v___x_5913_, 1, v___x_5912_);
v___x_5914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5914_, 0, v___y_5877_);
lean_ctor_set(v___x_5914_, 1, v___x_5913_);
lean_inc_ref(v___x_5914_);
v___x_5915_ = l_Lean_mkConst(v___x_5908_, v___x_5914_);
lean_inc_ref(v___y_5889_);
lean_inc_ref(v___y_5884_);
lean_inc_ref(v_m_5898_);
v___x_5916_ = l_Lean_mkApp3(v___x_5915_, v_m_5898_, v___y_5884_, v___y_5889_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkInstMVar(v___x_5916_, v___x_5892_, v___y_5873_, v___y_5876_, v___y_5886_, v___y_5888_, v___y_5880_, v___y_5885_);
v___y_5917_ = _res.v0;
v___y_5918_ = _res.v1;
}
if (v___y_5918_ == 0)
{
lean_object* v___x_5919_; lean_object* v___x_5920_; lean_object* v___x_5921_; 
v___x_5919_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__8));
v___x_5920_ = l_Lean_mkConst(v___x_5919_, v___x_5914_);
lean_inc(v_fst_5903_);
lean_inc_ref(v___y_5875_);
lean_inc(v_snd_5904_);
lean_inc_ref(v___y_5889_);
lean_inc_ref(v___y_5884_);
lean_inc_ref(v_m_5898_);
v___x_5921_ = l_Lean_mkApp7(v___x_5920_, v_m_5898_, v___y_5884_, v___y_5889_, v___y_5917_, v_snd_5904_, v___y_5875_, v_fst_5903_);
lean_inc(v_u_5899_);
v___y_5799_ = v___y_5856_;
v___y_5800_ = v___y_5857_;
v___y_5801_ = v_u_5899_;
v___y_5802_ = v___y_5858_;
v___y_5803_ = v___y_5859_;
v___y_5804_ = v___y_5860_;
v___y_5805_ = v___y_5891_;
v___y_5806_ = v___y_5861_;
v___y_5807_ = v_fst_5903_;
v___y_5808_ = v___y_5862_;
v___y_5809_ = v___y_5863_;
v___y_5810_ = v___y_5864_;
v___y_5811_ = v_snd_5904_;
v___y_5812_ = v___x_5892_;
v___y_5813_ = v___y_5865_;
v___y_5814_ = v_v_5900_;
v___y_5815_ = v___y_5866_;
v___y_5816_ = v___y_5867_;
v___y_5817_ = v___y_5868_;
v___y_5818_ = v___y_5856_;
v___y_5819_ = v___y_5879_;
v___y_5820_ = v___y_5881_;
v___y_5821_ = v___y_5883_;
v___y_5822_ = v___y_5871_;
v___y_5823_ = v___y_5872_;
v___y_5824_ = v___y_5884_;
v___y_5825_ = v___y_5874_;
v___y_5826_ = v___y_5875_;
v___y_5827_ = v___y_5887_;
v___y_5828_ = v___y_5889_;
v___y_5829_ = v___y_5890_;
v_fst_5830_ = v___x_5921_;
v_snd_5831_ = v___x_5892_;
v___y_5832_ = v___y_5882_;
v___y_5833_ = v___y_5873_;
v___y_5834_ = v___y_5876_;
v___y_5835_ = v___y_5886_;
v___y_5836_ = v___y_5888_;
v___y_5837_ = v___y_5880_;
v___y_5838_ = v___y_5885_;
goto v___jp_5798_;
}
else
{
lean_dec_ref_known(v___x_5914_, 2);
lean_dec(v_snd_5904_);
lean_dec(v_fst_5903_);
lean_dec(v___y_5891_);
lean_dec(v___y_5890_);
lean_dec_ref(v___y_5889_);
lean_dec(v___y_5887_);
lean_dec_ref(v___y_5884_);
lean_dec_ref(v___y_5883_);
lean_dec_ref(v___y_5879_);
lean_dec_ref(v___y_5875_);
lean_dec(v___y_5872_);
lean_dec_ref(v___y_5871_);
lean_dec(v___y_5868_);
lean_dec_ref(v___y_5867_);
lean_dec_ref(v___y_5866_);
lean_dec(v___y_5865_);
lean_dec_ref(v___y_5864_);
lean_dec(v___y_5863_);
lean_dec_ref(v___y_5862_);
lean_dec_ref(v___y_5861_);
lean_dec(v___y_5860_);
lean_dec_ref(v___y_5859_);
lean_dec(v___y_5858_);
lean_dec_ref(v___y_5857_);
struct lean_results_1 _res = {v___y_5917_, v___y_5918_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_5957_; 
lean_del_object(v___x_5896_);
lean_dec(v___y_5891_);
lean_dec(v___y_5890_);
lean_dec_ref(v___y_5889_);
lean_dec(v___y_5887_);
lean_dec_ref(v___y_5884_);
lean_dec_ref(v___y_5883_);
lean_dec_ref(v___y_5879_);
lean_dec(v___y_5877_);
lean_dec_ref(v___y_5875_);
lean_dec(v___y_5874_);
lean_dec(v___y_5872_);
lean_dec_ref(v___y_5871_);
lean_dec(v___y_5869_);
lean_dec(v___y_5868_);
lean_dec_ref(v___y_5867_);
lean_dec_ref(v___y_5866_);
lean_dec(v___y_5865_);
lean_dec_ref(v___y_5864_);
lean_dec(v___y_5863_);
lean_dec_ref(v___y_5862_);
lean_dec_ref(v___y_5861_);
lean_dec(v___y_5860_);
lean_dec_ref(v___y_5859_);
lean_dec(v___y_5858_);
lean_dec_ref(v___y_5857_);
v_tag_5957_ = 1;
struct lean_results_1 _res = {v___y_5901_, v_tag_5957_};
return _res;
}
}
}
else
{
lean_object* v_a_5959_; uint8_t v_tag_5960_; 
lean_dec(v___y_5891_);
lean_dec(v___y_5890_);
lean_dec_ref(v___y_5889_);
lean_dec(v___y_5887_);
lean_dec_ref(v___y_5884_);
lean_dec_ref(v___y_5883_);
lean_dec_ref(v___y_5879_);
lean_dec(v___y_5877_);
lean_dec_ref(v___y_5875_);
lean_dec(v___y_5874_);
lean_dec(v___y_5872_);
lean_dec_ref(v___y_5871_);
lean_dec(v___y_5869_);
lean_dec(v___y_5868_);
lean_dec_ref(v___y_5867_);
lean_dec_ref(v___y_5866_);
lean_dec(v___y_5865_);
lean_dec_ref(v___y_5864_);
lean_dec(v___y_5863_);
lean_dec_ref(v___y_5862_);
lean_dec_ref(v___y_5861_);
lean_dec(v___y_5860_);
lean_dec_ref(v___y_5859_);
lean_dec(v___y_5858_);
lean_dec_ref(v___y_5857_);
v_a_5959_ = lean_ctor_get(v___x_5893_, 0);
lean_inc(v_a_5959_);
lean_dec_ref_known(v___x_5893_, 1);
v_tag_5960_ = 1;
struct lean_results_1 _res = {v_a_5959_, v_tag_5960_};
return _res;
}
}
v___jp_5961_:
{
uint8_t v_returnsEarly_5997_; lean_object* v___x_5998_; lean_object* v___f_5999_; 
v_returnsEarly_5997_ = lean_ctor_get_uint8(v___y_5990_, sizeof(void*)*2 + 2);
lean_dec_ref(v___y_5990_);
v___x_5998_ = lean_box(v_returnsEarly_5997_);
lean_inc_ref(v___y_5967_);
lean_inc_ref(v___y_5971_);
lean_inc_ref(v___y_5996_);
v___f_5999_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__2___boxed), 13, 5);
lean_closure_set(v___f_5999_, 0, v___y_5996_);
lean_closure_set(v___f_5999_, 1, v___y_5971_);
lean_closure_set(v___f_5999_, 2, v___x_5998_);
lean_closure_set(v___f_5999_, 3, v___x_5611_);
lean_closure_set(v___f_5999_, 4, v___y_5967_);
if (v_returnsEarly_5997_ == 0)
{
size_t v_sz_6000_; size_t v___x_6001_; lean_object* v___x_6002_; lean_object* v___x_6003_; 
lean_dec(v___y_5992_);
v_sz_6000_ = lean_array_size(v___y_5996_);
v___x_6001_ = ((size_t)0ULL);
lean_inc_ref_n(v___y_5996_, 2);
v___x_6002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoFor_spec__2(v_sz_6000_, v___x_6001_, v___y_5996_);
v___x_6003_ = lean_array_to_list(v___x_6002_);
v___y_5856_ = v_returnsEarly_5997_;
v___y_5857_ = v___y_5996_;
v___y_5858_ = v___y_5964_;
v___y_5859_ = v___y_5967_;
v___y_5860_ = v___y_5966_;
v___y_5861_ = v___f_5999_;
v___y_5862_ = v___y_5962_;
v___y_5863_ = v___y_5963_;
v___y_5864_ = v___y_5965_;
v___y_5865_ = v___y_5968_;
v___y_5866_ = v___y_5969_;
v___y_5867_ = v___y_5970_;
v___y_5868_ = v___y_5972_;
v___y_5869_ = v___y_5975_;
v___y_5870_ = v___y_5976_;
v___y_5871_ = v___y_5979_;
v___y_5872_ = v___y_5980_;
v___y_5873_ = v___y_5984_;
v___y_5874_ = v___y_5985_;
v___y_5875_ = v___y_5986_;
v___y_5876_ = v___y_5988_;
v___y_5877_ = v___y_5991_;
v___y_5878_ = v___y_5994_;
v___y_5879_ = v___y_5996_;
v___y_5880_ = v___y_5973_;
v___y_5881_ = v___y_5974_;
v___y_5882_ = v___y_5977_;
v___y_5883_ = v___y_5978_;
v___y_5884_ = v___y_5981_;
v___y_5885_ = v___y_5983_;
v___y_5886_ = v___y_5982_;
v___y_5887_ = v___y_5987_;
v___y_5888_ = v___y_5989_;
v___y_5889_ = v___y_5993_;
v___y_5890_ = v___y_5995_;
v___y_5891_ = v___x_6003_;
goto v___jp_5855_;
}
else
{
size_t v_sz_6004_; size_t v___x_6005_; lean_object* v___x_6006_; lean_object* v___x_6007_; lean_object* v___x_6008_; 
v_sz_6004_ = lean_array_size(v___y_5996_);
v___x_6005_ = ((size_t)0ULL);
lean_inc_ref_n(v___y_5996_, 2);
v___x_6006_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_elabDoFor_spec__2(v_sz_6004_, v___x_6005_, v___y_5996_);
v___x_6007_ = lean_array_to_list(v___x_6006_);
v___x_6008_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6008_, 0, v___y_5992_);
lean_ctor_set(v___x_6008_, 1, v___x_6007_);
v___y_5856_ = v_returnsEarly_5997_;
v___y_5857_ = v___y_5996_;
v___y_5858_ = v___y_5964_;
v___y_5859_ = v___y_5967_;
v___y_5860_ = v___y_5966_;
v___y_5861_ = v___f_5999_;
v___y_5862_ = v___y_5962_;
v___y_5863_ = v___y_5963_;
v___y_5864_ = v___y_5965_;
v___y_5865_ = v___y_5968_;
v___y_5866_ = v___y_5969_;
v___y_5867_ = v___y_5970_;
v___y_5868_ = v___y_5972_;
v___y_5869_ = v___y_5975_;
v___y_5870_ = v___y_5976_;
v___y_5871_ = v___y_5979_;
v___y_5872_ = v___y_5980_;
v___y_5873_ = v___y_5984_;
v___y_5874_ = v___y_5985_;
v___y_5875_ = v___y_5986_;
v___y_5876_ = v___y_5988_;
v___y_5877_ = v___y_5991_;
v___y_5878_ = v___y_5994_;
v___y_5879_ = v___y_5996_;
v___y_5880_ = v___y_5973_;
v___y_5881_ = v___y_5974_;
v___y_5882_ = v___y_5977_;
v___y_5883_ = v___y_5978_;
v___y_5884_ = v___y_5981_;
v___y_5885_ = v___y_5983_;
v___y_5886_ = v___y_5982_;
v___y_5887_ = v___y_5987_;
v___y_5888_ = v___y_5989_;
v___y_5889_ = v___y_5993_;
v___y_5890_ = v___y_5995_;
v___y_5891_ = v___x_6008_;
goto v___jp_5855_;
}
}
v___jp_6009_:
{
lean_object* v___x_6029_; lean_object* v___y_6030_; uint8_t v___y_6031_; 
lean_inc(v___y_6027_);
v___x_6029_ = lean_array_push(v___y_6028_, v___y_6027_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_checkMutVarsForShadowing(v___x_6029_, v___y_6017_, v___y_6021_, v___y_6025_, v___y_6022_, v___y_6026_, v___y_6014_, v___y_6023_);
v___y_6030_ = _res.v0;
v___y_6031_ = _res.v1;
}
lean_dec_ref(v___x_6029_);
if (v___y_6031_ == 0)
{
lean_object* v___y_6032_; uint8_t v___y_6033_; 
lean_dec(v___y_6030_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v___y_6022_, v___y_6026_, v___y_6014_, v___y_6023_);
v___y_6032_ = _res.v0;
v___y_6033_ = _res.v1;
}
if (v___y_6033_ == 0)
{
lean_object* v___y_6034_; uint8_t v___y_6035_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v___y_6022_, v___y_6026_, v___y_6014_, v___y_6023_);
v___y_6034_ = _res.v0;
v___y_6035_ = _res.v1;
}
if (v___y_6035_ == 0)
{
lean_object* v___x_6036_; lean_object* v___x_6037_; lean_object* v___x_6038_; uint8_t v___x_6039_; lean_object* v___x_6040_; lean_object* v___y_6041_; uint8_t v___y_6042_; 
lean_inc(v___y_6032_);
v___x_6036_ = l_Lean_Level_succ___override(v___y_6032_);
v___x_6037_ = l_Lean_mkSort(v___x_6036_);
v___x_6038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6038_, 0, v___x_6037_);
v___x_6039_ = 0;
v___x_6040_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__17));
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_6038_, v___x_6039_, v___x_6040_, v___y_6022_, v___y_6026_, v___y_6014_, v___y_6023_);
v___y_6041_ = _res.v0;
v___y_6042_ = _res.v1;
}
if (v___y_6042_ == 0)
{
lean_object* v___f_6043_; lean_object* v___x_6044_; lean_object* v___x_6045_; lean_object* v___x_6046_; lean_object* v___x_6047_; lean_object* v___y_6048_; uint8_t v___y_6049_; 
lean_inc(v___y_6041_);
v___f_6043_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__0___boxed), 10, 1);
lean_closure_set(v___f_6043_, 0, v___y_6041_);
lean_inc(v___y_6034_);
v___x_6044_ = l_Lean_Level_succ___override(v___y_6034_);
v___x_6045_ = l_Lean_mkSort(v___x_6044_);
v___x_6046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6046_, 0, v___x_6045_);
v___x_6047_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__19));
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_6046_, v___x_6039_, v___x_6047_, v___y_6022_, v___y_6026_, v___y_6014_, v___y_6023_);
v___y_6048_ = _res.v0;
v___y_6049_ = _res.v1;
}
if (v___y_6049_ == 0)
{
lean_object* v___x_6050_; lean_object* v___x_6051_; lean_object* v___y_6052_; uint8_t v___y_6053_; 
lean_inc(v___y_6048_);
v___x_6050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6050_, 0, v___y_6048_);
v___x_6051_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabTermEnsuringType(v___y_6015_, v___x_6050_, v___x_5614_, v___x_5614_, v___x_6051_, v___y_6021_, v___y_6025_, v___y_6022_, v___y_6026_, v___y_6014_, v___y_6023_);
v___y_6052_ = _res.v0;
v___y_6053_ = _res.v1;
}
if (v___y_6053_ == 0)
{
lean_object* v_monadInfo_6054_; lean_object* v_mutVars_6055_; lean_object* v_controlInfoCache_6056_; lean_object* v___y_6057_; uint8_t v___y_6058_; 
v_monadInfo_6054_ = lean_ctor_get(v___y_6017_, 0);
v_mutVars_6055_ = lean_ctor_get(v___y_6017_, 1);
v_controlInfoCache_6056_ = lean_ctor_get(v___y_6017_, 6);
{
struct lean_results_1 _res = l_Lean_Elab_Do_inferControlInfoSeq(v___y_6018_, v_controlInfoCache_6056_, v___y_6021_, v___y_6025_, v___y_6022_, v___y_6026_, v___y_6014_, v___y_6023_);
v___y_6057_ = _res.v0;
v___y_6058_ = _res.v1;
}
if (v___y_6058_ == 0)
{
lean_object* v___y_6059_; uint8_t v___y_6060_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getReturnCont___redArg(v___y_6017_);
v___y_6059_ = _res.v0;
v___y_6060_ = _res.v1;
}
if (v___y_6060_ == 0)
{
lean_object* v___x_6061_; lean_object* v___y_6062_; uint8_t v___y_6063_; 
v___x_6061_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__21));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_6061_, v___y_6014_, v___y_6023_);
v___y_6062_ = _res.v0;
v___y_6063_ = _res.v1;
}
if (v___y_6063_ == 0)
{
lean_object* v___x_6064_; lean_object* v___x_6065_; uint8_t v___x_6066_; 
v___x_6064_ = lean_array_get_size(v_mutVars_6055_);
v___x_6065_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__4));
v___x_6066_ = lean_nat_dec_lt(v___x_5611_, v___x_6064_);
if (v___x_6066_ == 0)
{
lean_inc_ref(v___f_6043_);
lean_inc(v___y_6041_);
lean_inc(v___y_6034_);
lean_inc(v___y_6052_);
lean_inc(v___y_6032_);
lean_inc(v___y_6048_);
v___y_5962_ = v___y_6048_;
v___y_5963_ = v___y_6010_;
v___y_5964_ = v___y_6032_;
v___y_5965_ = v___y_6052_;
v___y_5966_ = v___y_6011_;
v___y_5967_ = v___y_6059_;
v___y_5968_ = v___y_6034_;
v___y_5969_ = v___y_6012_;
v___y_5970_ = v___y_6041_;
v___y_5971_ = v_monadInfo_6054_;
v___y_5972_ = v___y_6013_;
v___y_5973_ = v___y_6014_;
v___y_5974_ = v___y_6016_;
v___y_5975_ = v___y_6032_;
v___y_5976_ = v___x_6039_;
v___y_5977_ = v___y_6017_;
v___y_5978_ = v___f_6043_;
v___y_5979_ = v___f_6043_;
v___y_5980_ = v___y_6019_;
v___y_5981_ = v___y_6048_;
v___y_5982_ = v___y_6022_;
v___y_5983_ = v___y_6023_;
v___y_5984_ = v___y_6021_;
v___y_5985_ = v___y_6020_;
v___y_5986_ = v___y_6052_;
v___y_5987_ = v___y_6024_;
v___y_5988_ = v___y_6025_;
v___y_5989_ = v___y_6026_;
v___y_5990_ = v___y_6057_;
v___y_5991_ = v___y_6034_;
v___y_5992_ = v___y_6062_;
v___y_5993_ = v___y_6041_;
v___y_5994_ = v_monadInfo_6054_;
v___y_5995_ = v___y_6027_;
v___y_5996_ = v___x_6065_;
goto v___jp_5961_;
}
else
{
size_t v___x_6067_; size_t v___x_6068_; lean_object* v___x_6069_; 
v___x_6067_ = ((size_t)0ULL);
v___x_6068_ = lean_usize_of_nat(v___x_6064_);
v___x_6069_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__7(v___y_6057_, v_mutVars_6055_, v___x_6067_, v___x_6068_, v___x_6065_);
lean_inc_ref(v___f_6043_);
lean_inc(v___y_6041_);
lean_inc(v___y_6034_);
lean_inc(v___y_6052_);
lean_inc(v___y_6032_);
lean_inc(v___y_6048_);
v___y_5962_ = v___y_6048_;
v___y_5963_ = v___y_6010_;
v___y_5964_ = v___y_6032_;
v___y_5965_ = v___y_6052_;
v___y_5966_ = v___y_6011_;
v___y_5967_ = v___y_6059_;
v___y_5968_ = v___y_6034_;
v___y_5969_ = v___y_6012_;
v___y_5970_ = v___y_6041_;
v___y_5971_ = v_monadInfo_6054_;
v___y_5972_ = v___y_6013_;
v___y_5973_ = v___y_6014_;
v___y_5974_ = v___y_6016_;
v___y_5975_ = v___y_6032_;
v___y_5976_ = v___x_6039_;
v___y_5977_ = v___y_6017_;
v___y_5978_ = v___f_6043_;
v___y_5979_ = v___f_6043_;
v___y_5980_ = v___y_6019_;
v___y_5981_ = v___y_6048_;
v___y_5982_ = v___y_6022_;
v___y_5983_ = v___y_6023_;
v___y_5984_ = v___y_6021_;
v___y_5985_ = v___y_6020_;
v___y_5986_ = v___y_6052_;
v___y_5987_ = v___y_6024_;
v___y_5988_ = v___y_6025_;
v___y_5989_ = v___y_6026_;
v___y_5990_ = v___y_6057_;
v___y_5991_ = v___y_6034_;
v___y_5992_ = v___y_6062_;
v___y_5993_ = v___y_6041_;
v___y_5994_ = v_monadInfo_6054_;
v___y_5995_ = v___y_6027_;
v___y_5996_ = v___x_6069_;
goto v___jp_5961_;
}
}
else
{
uint8_t v_tag_6070_; 
lean_dec(v___y_6059_);
lean_dec(v___y_6057_);
lean_dec(v___y_6052_);
lean_dec(v___y_6048_);
lean_dec_ref(v___f_6043_);
lean_dec(v___y_6041_);
lean_dec(v___y_6034_);
lean_dec(v___y_6032_);
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
v_tag_6070_ = 1;
struct lean_results_1 _res = {v___y_6062_, v_tag_6070_};
return _res;
}
}
else
{
uint8_t v_tag_6071_; 
lean_dec(v___y_6057_);
lean_dec(v___y_6052_);
lean_dec(v___y_6048_);
lean_dec_ref(v___f_6043_);
lean_dec(v___y_6041_);
lean_dec(v___y_6034_);
lean_dec(v___y_6032_);
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
v_tag_6071_ = 1;
struct lean_results_1 _res = {v___y_6059_, v_tag_6071_};
return _res;
}
}
else
{
uint8_t v_tag_6072_; 
lean_dec(v___y_6052_);
lean_dec(v___y_6048_);
lean_dec_ref(v___f_6043_);
lean_dec(v___y_6041_);
lean_dec(v___y_6034_);
lean_dec(v___y_6032_);
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
v_tag_6072_ = 1;
struct lean_results_1 _res = {v___y_6057_, v_tag_6072_};
return _res;
}
}
else
{
lean_dec(v___y_6048_);
lean_dec_ref(v___f_6043_);
lean_dec(v___y_6041_);
lean_dec(v___y_6034_);
lean_dec(v___y_6032_);
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6018_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
struct lean_results_1 _res = {v___y_6052_, v___y_6053_};
return _res;
}
}
else
{
lean_dec_ref(v___f_6043_);
lean_dec(v___y_6041_);
lean_dec(v___y_6034_);
lean_dec(v___y_6032_);
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6018_);
lean_dec(v___y_6015_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
struct lean_results_1 _res = {v___y_6048_, v___y_6049_};
return _res;
}
}
else
{
lean_dec(v___y_6034_);
lean_dec(v___y_6032_);
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6018_);
lean_dec(v___y_6015_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
struct lean_results_1 _res = {v___y_6041_, v___y_6042_};
return _res;
}
}
else
{
uint8_t v_tag_6073_; 
lean_dec(v___y_6032_);
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6018_);
lean_dec(v___y_6015_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
v_tag_6073_ = 1;
struct lean_results_1 _res = {v___y_6034_, v_tag_6073_};
return _res;
}
}
else
{
uint8_t v_tag_6074_; 
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6018_);
lean_dec(v___y_6015_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
v_tag_6074_ = 1;
struct lean_results_1 _res = {v___y_6032_, v_tag_6074_};
return _res;
}
}
else
{
uint8_t v_tag_6075_; 
lean_dec(v___y_6027_);
lean_dec(v___y_6024_);
lean_dec(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec(v___y_6018_);
lean_dec(v___y_6015_);
lean_dec(v___y_6013_);
lean_dec_ref(v___y_6012_);
lean_dec(v___y_6011_);
lean_dec(v___y_6010_);
v_tag_6075_ = 1;
struct lean_results_1 _res = {v___y_6030_, v_tag_6075_};
return _res;
}
}
v___jp_6077_:
{
lean_object* v___y_6095_; uint8_t v___y_6096_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_DoElemCont_ensureUnitAt(v_dec_5593_, v_tk_6076_, v___y_6088_, v___y_6089_, v___y_6090_, v___y_6091_, v___y_6092_, v___y_6093_, v___y_6094_);
v___y_6095_ = _res.v0;
v___y_6096_ = _res.v1;
}
lean_dec(v_tk_6076_);
if (v___y_6096_ == 0)
{
if (!lean_is_scalar(v___y_6084_))
{
lean_object* v_val_6098_; lean_object* v___x_6099_; lean_object* v___x_6100_; 
v_val_6098_ = lean_ctor_get(v___y_6084_, 0);
v___x_6099_ = lean_mk_empty_array_with_capacity(v___x_5606_);
lean_inc(v_val_6098_);
v___x_6100_ = lean_array_push(v___x_6099_, v_val_6098_);
v___y_6010_ = v___y_6078_;
v___y_6011_ = v___y_6079_;
v___y_6012_ = v___y_6095_;
v___y_6013_ = v___y_6080_;
v___y_6014_ = v___y_6093_;
v___y_6015_ = v___y_6083_;
v___y_6016_ = v___y_6082_;
v___y_6017_ = v___y_6088_;
v___y_6018_ = v___y_6085_;
v___y_6019_ = v___y_6081_;
v___y_6020_ = v___y_6084_;
v___y_6021_ = v___y_6089_;
v___y_6022_ = v___y_6091_;
v___y_6023_ = v___y_6094_;
v___y_6024_ = v___y_6086_;
v___y_6025_ = v___y_6090_;
v___y_6026_ = v___y_6092_;
v___y_6027_ = v___y_6087_;
v___y_6028_ = v___x_6100_;
goto v___jp_6009_;
}
else
{
lean_object* v___x_6097_; 
v___x_6097_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__9));
v___y_6010_ = v___y_6078_;
v___y_6011_ = v___y_6079_;
v___y_6012_ = v___y_6095_;
v___y_6013_ = v___y_6080_;
v___y_6014_ = v___y_6093_;
v___y_6015_ = v___y_6083_;
v___y_6016_ = v___y_6082_;
v___y_6017_ = v___y_6088_;
v___y_6018_ = v___y_6085_;
v___y_6019_ = v___y_6081_;
v___y_6020_ = v___y_6084_;
v___y_6021_ = v___y_6089_;
v___y_6022_ = v___y_6091_;
v___y_6023_ = v___y_6094_;
v___y_6024_ = v___y_6086_;
v___y_6025_ = v___y_6090_;
v___y_6026_ = v___y_6092_;
v___y_6027_ = v___y_6087_;
v___y_6028_ = v___x_6097_;
goto v___jp_6009_;
}
}
else
{
uint8_t v_tag_6101_; 
lean_dec(v___y_6087_);
lean_dec(v___y_6086_);
lean_dec(v___y_6085_);
lean_dec(v___y_6084_);
lean_dec(v___y_6083_);
lean_dec(v___y_6081_);
lean_dec(v___y_6080_);
lean_dec(v___y_6079_);
lean_dec(v___y_6078_);
v_tag_6101_ = 1;
struct lean_results_1 _res = {v___y_6095_, v_tag_6101_};
return _res;
}
}
v___jp_6102_:
{
if (lean_obj_tag(v___y_6110_) == 1)
{
lean_object* v_val_6119_; lean_object* v___x_6120_; lean_object* v___x_6121_; lean_object* v___y_6122_; uint8_t v___y_6123_; 
v_val_6119_ = lean_ctor_get(v___y_6110_, 0);
v___x_6120_ = l_Lean_Syntax_getArg(v_val_6119_, v___x_5611_);
v___x_6121_ = lean_obj_once(&l_Lean_Elab_Do_elabDoFor___closed__23, &l_Lean_Elab_Do_elabDoFor___closed__23_once, _init_l_Lean_Elab_Do_elabDoFor___closed__23);
{
struct lean_results_1 _res = l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8(v___x_6120_, v___x_6121_, v___y_6112_, v___y_6111_, v___y_6115_, v___y_6114_, v___y_6106_, v___y_6108_, v___y_6117_);
v___y_6122_ = _res.v0;
v___y_6123_ = _res.v1;
}
lean_dec(v___x_6120_);
if (v___y_6123_ == 0)
{
lean_dec(v___y_6122_);
lean_inc(v___y_6104_);
v___y_6078_ = v___y_6113_;
v___y_6079_ = v___y_6104_;
v___y_6080_ = v___y_6118_;
v___y_6081_ = v___y_6110_;
v___y_6082_ = v___y_6107_;
v___y_6083_ = v___y_6103_;
v___y_6084_ = v___y_6116_;
v___y_6085_ = v___y_6104_;
v___y_6086_ = v___y_6109_;
v___y_6087_ = v___y_6105_;
v___y_6088_ = v___y_6112_;
v___y_6089_ = v___y_6111_;
v___y_6090_ = v___y_6115_;
v___y_6091_ = v___y_6114_;
v___y_6092_ = v___y_6106_;
v___y_6093_ = v___y_6108_;
v___y_6094_ = v___y_6117_;
goto v___jp_6077_;
}
else
{
uint8_t v_tag_6124_; 
lean_dec_ref_known(v___y_6110_, 1);
lean_dec(v___y_6118_);
lean_dec(v___y_6116_);
lean_dec(v___y_6113_);
lean_dec(v___y_6109_);
lean_dec(v___y_6105_);
lean_dec(v___y_6104_);
lean_dec(v___y_6103_);
lean_dec(v_tk_6076_);
lean_dec_ref(v_dec_5593_);
v_tag_6124_ = 1;
struct lean_results_1 _res = {v___y_6122_, v_tag_6124_};
return _res;
}
}
else
{
lean_inc(v___y_6104_);
v___y_6078_ = v___y_6113_;
v___y_6079_ = v___y_6104_;
v___y_6080_ = v___y_6118_;
v___y_6081_ = v___y_6110_;
v___y_6082_ = v___y_6107_;
v___y_6083_ = v___y_6103_;
v___y_6084_ = v___y_6116_;
v___y_6085_ = v___y_6104_;
v___y_6086_ = v___y_6109_;
v___y_6087_ = v___y_6105_;
v___y_6088_ = v___y_6112_;
v___y_6089_ = v___y_6111_;
v___y_6090_ = v___y_6115_;
v___y_6091_ = v___y_6114_;
v___y_6092_ = v___y_6106_;
v___y_6093_ = v___y_6108_;
v___y_6094_ = v___y_6117_;
goto v___jp_6077_;
}
}
v___jp_6125_:
{
lean_object* v___x_6141_; lean_object* v_body_6142_; 
v___x_6141_ = lean_unsigned_to_nat(5u);
v_body_6142_ = l_Lean_Syntax_getArg(v_stx_5592_, v___x_6141_);
lean_dec(v_stx_5592_);
if (lean_obj_tag(v___y_6131_) == 1)
{
lean_object* v_val_6143_; lean_object* v___x_6144_; lean_object* v___x_6145_; lean_object* v___y_6146_; uint8_t v___y_6147_; 
v_val_6143_ = lean_ctor_get(v___y_6131_, 0);
v___x_6144_ = l_Lean_Syntax_getArg(v_val_6143_, v___x_5611_);
v___x_6145_ = lean_obj_once(&l_Lean_Elab_Do_elabDoFor___closed__25, &l_Lean_Elab_Do_elabDoFor___closed__25_once, _init_l_Lean_Elab_Do_elabDoFor___closed__25);
{
struct lean_results_1 _res = l_Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8(v___x_6144_, v___x_6145_, v___y_6134_, v___y_6135_, v___y_6136_, v___y_6137_, v___y_6138_, v___y_6139_, v___y_6140_);
v___y_6146_ = _res.v0;
v___y_6147_ = _res.v1;
}
lean_dec(v___x_6144_);
if (v___y_6147_ == 0)
{
lean_dec(v___y_6146_);
v___y_6103_ = v___y_6128_;
v___y_6104_ = v_body_6142_;
v___y_6105_ = v___y_6132_;
v___y_6106_ = v___y_6138_;
v___y_6107_ = v___y_6129_;
v___y_6108_ = v___y_6139_;
v___y_6109_ = v___y_6131_;
v___y_6110_ = v_dec_x3f_6133_;
v___y_6111_ = v___y_6135_;
v___y_6112_ = v___y_6134_;
v___y_6113_ = v___y_6126_;
v___y_6114_ = v___y_6137_;
v___y_6115_ = v___y_6136_;
v___y_6116_ = v___y_6130_;
v___y_6117_ = v___y_6140_;
v___y_6118_ = v___y_6127_;
goto v___jp_6102_;
}
else
{
uint8_t v_tag_6148_; 
lean_dec_ref_known(v___y_6131_, 1);
lean_dec(v_body_6142_);
lean_dec(v_dec_x3f_6133_);
lean_dec(v___y_6132_);
lean_dec(v___y_6130_);
lean_dec(v___y_6128_);
lean_dec(v___y_6127_);
lean_dec(v___y_6126_);
lean_dec(v_tk_6076_);
lean_dec_ref(v_dec_5593_);
v_tag_6148_ = 1;
struct lean_results_1 _res = {v___y_6146_, v_tag_6148_};
return _res;
}
}
else
{
v___y_6103_ = v___y_6128_;
v___y_6104_ = v_body_6142_;
v___y_6105_ = v___y_6132_;
v___y_6106_ = v___y_6138_;
v___y_6107_ = v___y_6129_;
v___y_6108_ = v___y_6139_;
v___y_6109_ = v___y_6131_;
v___y_6110_ = v_dec_x3f_6133_;
v___y_6111_ = v___y_6135_;
v___y_6112_ = v___y_6134_;
v___y_6113_ = v___y_6126_;
v___y_6114_ = v___y_6137_;
v___y_6115_ = v___y_6136_;
v___y_6116_ = v___y_6130_;
v___y_6117_ = v___y_6140_;
v___y_6118_ = v___y_6127_;
goto v___jp_6102_;
}
}
v___jp_6149_:
{
lean_object* v___x_6165_; uint8_t v___x_6166_; 
v___x_6165_ = l_Lean_Syntax_getArg(v_stx_5592_, v___y_6152_);
v___x_6166_ = l_Lean_Syntax_isNone(v___x_6165_);
if (v___x_6166_ == 0)
{
uint8_t v___x_6167_; 
lean_inc(v___x_6165_);
v___x_6167_ = l_Lean_Syntax_matchesNull(v___x_6165_, v___x_5606_);
if (v___x_6167_ == 0)
{
lean_dec(v___x_6165_);
lean_dec(v_inv_x3f_6157_);
lean_dec(v___y_6156_);
lean_dec(v___y_6155_);
lean_dec(v___y_6154_);
lean_dec(v___y_6151_);
lean_dec(v___y_6150_);
lean_dec(v_tk_6076_);
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v_dec_x3f_6170_; lean_object* v___x_6171_; uint8_t v___x_6172_; 
v_dec_x3f_6170_ = l_Lean_Syntax_getArg(v___x_6165_, v___x_5611_);
lean_dec(v___x_6165_);
v___x_6171_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__17));
lean_inc(v_dec_x3f_6170_);
v___x_6172_ = l_Lean_Syntax_isOfKind(v_dec_x3f_6170_, v___x_6171_);
if (v___x_6172_ == 0)
{
lean_dec(v_dec_x3f_6170_);
lean_dec(v_inv_x3f_6157_);
lean_dec(v___y_6156_);
lean_dec(v___y_6155_);
lean_dec(v___y_6154_);
lean_dec(v___y_6151_);
lean_dec(v___y_6150_);
lean_dec(v_tk_6076_);
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_6175_; 
v___x_6175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6175_, 0, v_dec_x3f_6170_);
v___y_6126_ = v___y_6150_;
v___y_6127_ = v___y_6151_;
v___y_6128_ = v___y_6154_;
v___y_6129_ = v___y_6153_;
v___y_6130_ = v___y_6155_;
v___y_6131_ = v_inv_x3f_6157_;
v___y_6132_ = v___y_6156_;
v_dec_x3f_6133_ = v___x_6175_;
v___y_6134_ = v___y_6158_;
v___y_6135_ = v___y_6159_;
v___y_6136_ = v___y_6160_;
v___y_6137_ = v___y_6161_;
v___y_6138_ = v___y_6162_;
v___y_6139_ = v___y_6163_;
v___y_6140_ = v___y_6164_;
goto v___jp_6125_;
}
}
}
else
{
lean_object* v___x_6176_; 
lean_dec(v___x_6165_);
v___x_6176_ = lean_box(0);
v___y_6126_ = v___y_6150_;
v___y_6127_ = v___y_6151_;
v___y_6128_ = v___y_6154_;
v___y_6129_ = v___y_6153_;
v___y_6130_ = v___y_6155_;
v___y_6131_ = v_inv_x3f_6157_;
v___y_6132_ = v___y_6156_;
v_dec_x3f_6133_ = v___x_6176_;
v___y_6134_ = v___y_6158_;
v___y_6135_ = v___y_6159_;
v___y_6136_ = v___y_6160_;
v___y_6137_ = v___y_6161_;
v___y_6138_ = v___y_6162_;
v___y_6139_ = v___y_6163_;
v___y_6140_ = v___y_6164_;
goto v___jp_6125_;
}
}
v___jp_6177_:
{
lean_object* v_x_6186_; lean_object* v___x_6187_; uint8_t v___x_6188_; 
v_x_6186_ = l_Lean_Syntax_getArg(v___x_5612_, v___x_5606_);
v___x_6187_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__21));
lean_inc(v_x_6186_);
v___x_6188_ = l_Lean_Syntax_isOfKind(v_x_6186_, v___x_6187_);
if (v___x_6188_ == 0)
{
lean_dec(v_x_6186_);
lean_dec(v_h_x3f_6178_);
lean_dec(v_tk_6076_);
lean_dec(v___x_5612_);
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_6191_; lean_object* v___x_6192_; lean_object* v___x_6193_; lean_object* v___x_6194_; uint8_t v___x_6195_; 
v___x_6191_ = lean_unsigned_to_nat(2u);
v___x_6192_ = lean_unsigned_to_nat(3u);
v___x_6193_ = l_Lean_Syntax_getArg(v___x_5612_, v___x_6192_);
lean_dec(v___x_5612_);
v___x_6194_ = l_Lean_Syntax_getArg(v_stx_5592_, v___x_6191_);
v___x_6195_ = l_Lean_Syntax_isNone(v___x_6194_);
if (v___x_6195_ == 0)
{
uint8_t v___x_6196_; 
lean_inc(v___x_6194_);
v___x_6196_ = l_Lean_Syntax_matchesNull(v___x_6194_, v___x_5606_);
if (v___x_6196_ == 0)
{
lean_dec(v___x_6194_);
lean_dec(v___x_6193_);
lean_dec(v_x_6186_);
lean_dec(v_h_x3f_6178_);
lean_dec(v_tk_6076_);
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v_inv_x3f_6199_; lean_object* v___x_6200_; uint8_t v___x_6201_; 
v_inv_x3f_6199_ = l_Lean_Syntax_getArg(v___x_6194_, v___x_5611_);
lean_dec(v___x_6194_);
v___x_6200_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__19));
lean_inc(v_inv_x3f_6199_);
v___x_6201_ = l_Lean_Syntax_isOfKind(v_inv_x3f_6199_, v___x_6200_);
if (v___x_6201_ == 0)
{
lean_dec(v_inv_x3f_6199_);
lean_dec(v___x_6193_);
lean_dec(v_x_6186_);
lean_dec(v_h_x3f_6178_);
lean_dec(v_tk_6076_);
lean_dec_ref(v_dec_5593_);
lean_dec(v_stx_5592_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_destructInvariant_spec__0___redArg();
}
else
{
lean_object* v___x_6204_; 
v___x_6204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6204_, 0, v_inv_x3f_6199_);
lean_inc(v_x_6186_);
lean_inc(v_h_x3f_6178_);
v___y_6150_ = v_h_x3f_6178_;
v___y_6151_ = v_x_6186_;
v___y_6152_ = v___x_6192_;
v___y_6153_ = v___x_6191_;
v___y_6154_ = v___x_6193_;
v___y_6155_ = v_h_x3f_6178_;
v___y_6156_ = v_x_6186_;
v_inv_x3f_6157_ = v___x_6204_;
v___y_6158_ = v___y_6179_;
v___y_6159_ = v___y_6180_;
v___y_6160_ = v___y_6181_;
v___y_6161_ = v___y_6182_;
v___y_6162_ = v___y_6183_;
v___y_6163_ = v___y_6184_;
v___y_6164_ = v___y_6185_;
goto v___jp_6149_;
}
}
}
else
{
lean_object* v___x_6205_; 
lean_dec(v___x_6194_);
v___x_6205_ = lean_box(0);
lean_inc(v_x_6186_);
lean_inc(v_h_x3f_6178_);
v___y_6150_ = v_h_x3f_6178_;
v___y_6151_ = v_x_6186_;
v___y_6152_ = v___x_6192_;
v___y_6153_ = v___x_6191_;
v___y_6154_ = v___x_6193_;
v___y_6155_ = v_h_x3f_6178_;
v___y_6156_ = v_x_6186_;
v_inv_x3f_6157_ = v___x_6205_;
v___y_6158_ = v___y_6179_;
v___y_6159_ = v___y_6180_;
v___y_6160_ = v___y_6181_;
v___y_6161_ = v___y_6182_;
v___y_6162_ = v___y_6183_;
v___y_6163_ = v___y_6184_;
v___y_6164_ = v___y_6185_;
goto v___jp_6149_;
}
}
}
}
v___jp_5615_:
{
lean_object* v_doBlockResultType_5634_; lean_object* v___x_5635_; lean_object* v___x_5636_; lean_object* v___f_5637_; lean_object* v___y_5638_; uint8_t v___y_5639_; 
v_doBlockResultType_5634_ = lean_ctor_get(v___y_5627_, 3);
v___x_5635_ = lean_box(v___x_5614_);
v___x_5636_ = lean_box(v___y_5616_);
lean_inc(v___y_5621_);
lean_inc_ref(v_doBlockResultType_5634_);
v___f_5637_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___lam__4___boxed), 20, 11);
lean_closure_set(v___f_5637_, 0, v___x_5606_);
lean_closure_set(v___f_5637_, 1, v___x_5635_);
lean_closure_set(v___f_5637_, 2, v___x_5636_);
lean_closure_set(v___f_5637_, 3, v___y_5623_);
lean_closure_set(v___f_5637_, 4, v___y_5622_);
lean_closure_set(v___f_5637_, 5, v___y_5620_);
lean_closure_set(v___f_5637_, 6, v___y_5617_);
lean_closure_set(v___f_5637_, 7, v___y_5619_);
lean_closure_set(v___f_5637_, 8, v_doBlockResultType_5634_);
lean_closure_set(v___f_5637_, 9, v___y_5621_);
lean_closure_set(v___f_5637_, 10, v___y_5618_);
lean_inc_ref(v___y_5624_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___redArg(v___y_5625_, v___y_5624_, v___f_5637_, v___y_5627_, v___y_5628_, v___y_5629_, v___y_5630_, v___y_5631_, v___y_5632_, v___y_5633_);
v___y_5638_ = _res.v0;
v___y_5639_ = _res.v1;
}
if (v___y_5639_ == 0)
{
lean_inc_ref(v_doBlockResultType_5634_);
return l_Lean_Elab_Do_mkBindApp(v___y_5624_, v_doBlockResultType_5634_, v_forIn_5626_, v___y_5638_, v___y_5627_, v___y_5628_, v___y_5629_, v___y_5630_, v___y_5631_, v___y_5632_, v___y_5633_);
}
else
{
lean_dec_ref(v_forIn_5626_);
lean_dec_ref(v___y_5624_);
struct lean_results_1 _res = {v___y_5638_, v___y_5639_};
return _res;
}
}
v___jp_5642_:
{
lean_object* v___x_5671_; lean_object* v___y_5672_; uint8_t v___y_5673_; lean_object* v___x_5674_; uint8_t v___x_5675_; 
lean_inc_ref(v___y_5664_);
v___x_5671_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_5671_, 0, v___y_5663_);
lean_ctor_set(v___x_5671_, 1, v___y_5658_);
lean_ctor_set(v___x_5671_, 2, v___y_5654_);
lean_ctor_set(v___x_5671_, 3, v___y_5664_);
lean_ctor_set(v___x_5671_, 4, v___y_5659_);
lean_ctor_set(v___x_5671_, 5, v___y_5670_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_assertionLanguage_x3f_spec__0___redArg(v___y_5661_, v___y_5657_);
v___y_5672_ = _res.v0;
v___y_5673_ = _res.v1;
}
v___x_5674_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__1));
v___x_5675_ = l_Lean_Expr_isConstOf(v___y_5672_, v___x_5674_);
lean_dec(v___y_5672_);
if (v___x_5675_ == 0)
{
if (lean_obj_tag(v___y_5660_) == 1)
{
lean_object* v_val_5676_; lean_object* v___x_5677_; lean_object* v___y_5678_; uint8_t v___y_5679_; uint8_t v_tag_5680_; 
lean_dec_ref_known(v___x_5671_, 6);
lean_dec_ref(v___y_5669_);
lean_dec_ref(v___y_5666_);
lean_dec(v___y_5665_);
lean_dec_ref(v___y_5664_);
lean_dec(v___y_5662_);
lean_dec(v___y_5656_);
lean_dec(v___y_5650_);
lean_dec_ref(v___y_5649_);
lean_dec_ref(v___y_5647_);
lean_dec_ref(v___y_5646_);
lean_dec(v___y_5645_);
lean_dec_ref(v___y_5644_);
v_val_5676_ = lean_ctor_get(v___y_5660_, 0);
lean_inc(v_val_5676_);
lean_dec_ref_known(v___y_5660_, 1);
v___x_5677_ = lean_obj_once(&l_Lean_Elab_Do_elabDoFor___closed__3, &l_Lean_Elab_Do_elabDoFor___closed__3_once, _init_l_Lean_Elab_Do_elabDoFor___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_checkAssertionBinders_spec__0___redArg(v_val_5676_, v___x_5677_, v___y_5655_, v___y_5651_, v___y_5653_, v___y_5668_, v___y_5657_, v___y_5667_, v___y_5652_);
v___y_5678_ = _res.v0;
v___y_5679_ = _res.v1;
}
lean_dec(v_val_5676_);
v_tag_5680_ = 1;
struct lean_results_1 _res = {v___y_5678_, v_tag_5680_};
return _res;
}
else
{
lean_dec(v___y_5660_);
if (lean_obj_tag(v___y_5665_) == 1)
{
lean_object* v_val_5681_; lean_object* v___y_5682_; uint8_t v___y_5683_; 
lean_dec_ref(v___y_5666_);
v_val_5681_ = lean_ctor_get(v___y_5665_, 0);
lean_inc(v_val_5681_);
lean_dec_ref_known(v___y_5665_, 1);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInPureWithInvariant(v___x_5671_, v_val_5681_, v___y_5662_, v___y_5669_, v___y_5655_, v___y_5651_, v___y_5653_, v___y_5668_, v___y_5657_, v___y_5667_, v___y_5652_);
v___y_5682_ = _res.v0;
v___y_5683_ = _res.v1;
}
lean_dec(v___y_5662_);
if (v___y_5683_ == 0)
{
v___y_5616_ = v___y_5643_;
v___y_5617_ = v___y_5644_;
v___y_5618_ = v___y_5645_;
v___y_5619_ = v___y_5647_;
v___y_5620_ = v___y_5646_;
v___y_5621_ = v___y_5648_;
v___y_5622_ = v___y_5650_;
v___y_5623_ = v___y_5649_;
v___y_5624_ = v___y_5664_;
v___y_5625_ = v___y_5656_;
v_forIn_5626_ = v___y_5682_;
v___y_5627_ = v___y_5655_;
v___y_5628_ = v___y_5651_;
v___y_5629_ = v___y_5653_;
v___y_5630_ = v___y_5668_;
v___y_5631_ = v___y_5657_;
v___y_5632_ = v___y_5667_;
v___y_5633_ = v___y_5652_;
goto v___jp_5615_;
}
else
{
lean_dec_ref(v___y_5664_);
lean_dec(v___y_5656_);
lean_dec(v___y_5650_);
lean_dec_ref(v___y_5649_);
lean_dec_ref(v___y_5647_);
lean_dec_ref(v___y_5646_);
lean_dec(v___y_5645_);
lean_dec_ref(v___y_5644_);
struct lean_results_1 _res = {v___y_5682_, v___y_5683_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_5671_, 6);
lean_dec_ref(v___y_5669_);
lean_dec(v___y_5665_);
lean_dec(v___y_5662_);
v___y_5616_ = v___y_5643_;
v___y_5617_ = v___y_5644_;
v___y_5618_ = v___y_5645_;
v___y_5619_ = v___y_5647_;
v___y_5620_ = v___y_5646_;
v___y_5621_ = v___y_5648_;
v___y_5622_ = v___y_5650_;
v___y_5623_ = v___y_5649_;
v___y_5624_ = v___y_5664_;
v___y_5625_ = v___y_5656_;
v_forIn_5626_ = v___y_5666_;
v___y_5627_ = v___y_5655_;
v___y_5628_ = v___y_5651_;
v___y_5629_ = v___y_5653_;
v___y_5630_ = v___y_5668_;
v___y_5631_ = v___y_5657_;
v___y_5632_ = v___y_5667_;
v___y_5633_ = v___y_5652_;
goto v___jp_5615_;
}
}
}
else
{
lean_object* v___y_5684_; uint8_t v___y_5685_; 
lean_dec_ref(v___y_5669_);
lean_dec(v___y_5662_);
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkForInLoopGadget(v___x_5671_, v___y_5665_, v___y_5660_, v___y_5655_, v___y_5651_, v___y_5653_, v___y_5668_, v___y_5657_, v___y_5667_, v___y_5652_);
v___y_5684_ = _res.v0;
v___y_5685_ = _res.v1;
}
if (v___y_5685_ == 0)
{
if (lean_obj_tag(v___y_5684_) == 1)
{
lean_object* v_val_5686_; 
lean_dec_ref(v___y_5666_);
v_val_5686_ = lean_ctor_get(v___y_5684_, 0);
lean_inc(v_val_5686_);
lean_dec_ref_known(v___y_5684_, 1);
v___y_5616_ = v___y_5643_;
v___y_5617_ = v___y_5644_;
v___y_5618_ = v___y_5645_;
v___y_5619_ = v___y_5647_;
v___y_5620_ = v___y_5646_;
v___y_5621_ = v___y_5648_;
v___y_5622_ = v___y_5650_;
v___y_5623_ = v___y_5649_;
v___y_5624_ = v___y_5664_;
v___y_5625_ = v___y_5656_;
v_forIn_5626_ = v_val_5686_;
v___y_5627_ = v___y_5655_;
v___y_5628_ = v___y_5651_;
v___y_5629_ = v___y_5653_;
v___y_5630_ = v___y_5668_;
v___y_5631_ = v___y_5657_;
v___y_5632_ = v___y_5667_;
v___y_5633_ = v___y_5652_;
goto v___jp_5615_;
}
else
{
lean_dec(v___y_5684_);
v___y_5616_ = v___y_5643_;
v___y_5617_ = v___y_5644_;
v___y_5618_ = v___y_5645_;
v___y_5619_ = v___y_5647_;
v___y_5620_ = v___y_5646_;
v___y_5621_ = v___y_5648_;
v___y_5622_ = v___y_5650_;
v___y_5623_ = v___y_5649_;
v___y_5624_ = v___y_5664_;
v___y_5625_ = v___y_5656_;
v_forIn_5626_ = v___y_5666_;
v___y_5627_ = v___y_5655_;
v___y_5628_ = v___y_5651_;
v___y_5629_ = v___y_5653_;
v___y_5630_ = v___y_5668_;
v___y_5631_ = v___y_5657_;
v___y_5632_ = v___y_5667_;
v___y_5633_ = v___y_5652_;
goto v___jp_5615_;
}
}
else
{
uint8_t v_tag_5687_; 
lean_dec_ref(v___y_5666_);
lean_dec_ref(v___y_5664_);
lean_dec(v___y_5656_);
lean_dec(v___y_5650_);
lean_dec_ref(v___y_5649_);
lean_dec_ref(v___y_5647_);
lean_dec_ref(v___y_5646_);
lean_dec(v___y_5645_);
lean_dec_ref(v___y_5644_);
v_tag_5687_ = 1;
struct lean_results_1 _res = {v___y_5684_, v_tag_5687_};
return _res;
}
}
}
v___jp_5688_:
{
lean_object* v___y_5717_; uint8_t v___y_5718_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_mkStatePat(v___y_5698_, v___y_5697_, v___y_5702_, v___y_5699_, v___y_5700_, v___y_5715_, v___y_5705_, v___y_5714_, v___y_5701_);
v___y_5717_ = _res.v0;
v___y_5718_ = _res.v1;
}
if (v___y_5718_ == 0)
{
lean_object* v___x_5719_; lean_object* v___x_5720_; uint8_t v___x_5721_; 
v___x_5719_ = lean_array_get_size(v___y_5698_);
v___x_5720_ = ((lean_object*)(l_Lean_Elab_Do_elabDoFor___closed__4));
v___x_5721_ = lean_nat_dec_lt(v___x_5611_, v___x_5719_);
if (v___x_5721_ == 0)
{
lean_dec_ref(v___y_5698_);
v___y_5643_ = v___y_5689_;
v___y_5644_ = v___y_5690_;
v___y_5645_ = v___y_5691_;
v___y_5646_ = v___y_5693_;
v___y_5647_ = v___y_5692_;
v___y_5648_ = v___y_5694_;
v___y_5649_ = v___y_5696_;
v___y_5650_ = v___y_5695_;
v___y_5651_ = v___y_5699_;
v___y_5652_ = v___y_5701_;
v___y_5653_ = v___y_5700_;
v___y_5654_ = v___y_5703_;
v___y_5655_ = v___y_5702_;
v___y_5656_ = v___y_5704_;
v___y_5657_ = v___y_5705_;
v___y_5658_ = v___y_5707_;
v___y_5659_ = v___y_5717_;
v___y_5660_ = v___y_5706_;
v___y_5661_ = v___y_5708_;
v___y_5662_ = v___y_5709_;
v___y_5663_ = v___y_5711_;
v___y_5664_ = v___y_5710_;
v___y_5665_ = v___y_5713_;
v___y_5666_ = v___y_5712_;
v___y_5667_ = v___y_5714_;
v___y_5668_ = v___y_5715_;
v___y_5669_ = v___y_5716_;
v___y_5670_ = v___x_5720_;
goto v___jp_5642_;
}
else
{
size_t v___x_5722_; size_t v___x_5723_; lean_object* v___x_5724_; 
v___x_5722_ = ((size_t)0ULL);
v___x_5723_ = lean_usize_of_nat(v___x_5719_);
v___x_5724_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_elabDoFor_spec__6(v___y_5698_, v___x_5722_, v___x_5723_, v___x_5720_);
lean_dec_ref(v___y_5698_);
v___y_5643_ = v___y_5689_;
v___y_5644_ = v___y_5690_;
v___y_5645_ = v___y_5691_;
v___y_5646_ = v___y_5693_;
v___y_5647_ = v___y_5692_;
v___y_5648_ = v___y_5694_;
v___y_5649_ = v___y_5696_;
v___y_5650_ = v___y_5695_;
v___y_5651_ = v___y_5699_;
v___y_5652_ = v___y_5701_;
v___y_5653_ = v___y_5700_;
v___y_5654_ = v___y_5703_;
v___y_5655_ = v___y_5702_;
v___y_5656_ = v___y_5704_;
v___y_5657_ = v___y_5705_;
v___y_5658_ = v___y_5707_;
v___y_5659_ = v___y_5717_;
v___y_5660_ = v___y_5706_;
v___y_5661_ = v___y_5708_;
v___y_5662_ = v___y_5709_;
v___y_5663_ = v___y_5711_;
v___y_5664_ = v___y_5710_;
v___y_5665_ = v___y_5713_;
v___y_5666_ = v___y_5712_;
v___y_5667_ = v___y_5714_;
v___y_5668_ = v___y_5715_;
v___y_5669_ = v___y_5716_;
v___y_5670_ = v___x_5724_;
goto v___jp_5642_;
}
}
else
{
uint8_t v_tag_5725_; 
lean_dec_ref(v___y_5716_);
lean_dec(v___y_5713_);
lean_dec_ref(v___y_5712_);
lean_dec_ref(v___y_5711_);
lean_dec_ref(v___y_5710_);
lean_dec(v___y_5709_);
lean_dec_ref(v___y_5708_);
lean_dec_ref(v___y_5707_);
lean_dec(v___y_5706_);
lean_dec(v___y_5704_);
lean_dec_ref(v___y_5703_);
lean_dec_ref(v___y_5698_);
lean_dec_ref(v___y_5696_);
lean_dec(v___y_5695_);
lean_dec_ref(v___y_5693_);
lean_dec_ref(v___y_5692_);
lean_dec(v___y_5691_);
lean_dec_ref(v___y_5690_);
v_tag_5725_ = 1;
struct lean_results_1 _res = {v___y_5717_, v_tag_5725_};
return _res;
}
}
v___jp_5726_:
{
uint8_t v___x_5756_; lean_object* v___y_5757_; uint8_t v___y_5758_; 
v___x_5756_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclsD___at___00Lean_Elab_Do_elabDoFor_spec__5(v___y_5755_, v___y_5736_, v___x_5756_, v___y_5741_, v___y_5738_, v___y_5739_, v___y_5753_, v___y_5743_, v___y_5752_, v___y_5740_);
v___y_5757_ = _res.v0;
v___y_5758_ = _res.v1;
}
if (v___y_5758_ == 0)
{
lean_object* v___x_5759_; 
lean_inc(v___y_5757_);
v___x_5759_ = l_Lean_Expr_app___override(v___y_5744_, v___y_5757_);
if (!lean_is_scalar(v___y_5751_))
{
v___y_5689_ = v___y_5727_;
v___y_5690_ = v___y_5728_;
v___y_5691_ = v___y_5729_;
v___y_5692_ = v___y_5731_;
v___y_5693_ = v___y_5730_;
v___y_5694_ = v___y_5732_;
v___y_5695_ = v___y_5734_;
v___y_5696_ = v___y_5733_;
v___y_5697_ = v___y_5735_;
v___y_5698_ = v___y_5737_;
v___y_5699_ = v___y_5738_;
v___y_5700_ = v___y_5739_;
v___y_5701_ = v___y_5740_;
v___y_5702_ = v___y_5741_;
v___y_5703_ = v___y_5757_;
v___y_5704_ = v___y_5742_;
v___y_5705_ = v___y_5743_;
v___y_5706_ = v___y_5746_;
v___y_5707_ = v___y_5745_;
v___y_5708_ = v___y_5747_;
v___y_5709_ = v___y_5748_;
v___y_5710_ = v___y_5750_;
v___y_5711_ = v___y_5749_;
v___y_5712_ = v___x_5759_;
v___y_5713_ = v___y_5751_;
v___y_5714_ = v___y_5752_;
v___y_5715_ = v___y_5753_;
v___y_5716_ = v___y_5754_;
goto v___jp_5688_;
}
else
{
if (!lean_is_scalar(v___y_5746_))
{
v___y_5689_ = v___y_5727_;
v___y_5690_ = v___y_5728_;
v___y_5691_ = v___y_5729_;
v___y_5692_ = v___y_5731_;
v___y_5693_ = v___y_5730_;
v___y_5694_ = v___y_5732_;
v___y_5695_ = v___y_5734_;
v___y_5696_ = v___y_5733_;
v___y_5697_ = v___y_5735_;
v___y_5698_ = v___y_5737_;
v___y_5699_ = v___y_5738_;
v___y_5700_ = v___y_5739_;
v___y_5701_ = v___y_5740_;
v___y_5702_ = v___y_5741_;
v___y_5703_ = v___y_5757_;
v___y_5704_ = v___y_5742_;
v___y_5705_ = v___y_5743_;
v___y_5706_ = v___y_5746_;
v___y_5707_ = v___y_5745_;
v___y_5708_ = v___y_5747_;
v___y_5709_ = v___y_5748_;
v___y_5710_ = v___y_5750_;
v___y_5711_ = v___y_5749_;
v___y_5712_ = v___x_5759_;
v___y_5713_ = v___y_5751_;
v___y_5714_ = v___y_5752_;
v___y_5715_ = v___y_5753_;
v___y_5716_ = v___y_5754_;
goto v___jp_5688_;
}
else
{
lean_dec(v___y_5757_);
lean_dec_ref(v___y_5754_);
lean_dec_ref(v___y_5749_);
lean_dec(v___y_5748_);
lean_dec_ref(v___y_5747_);
lean_dec_ref(v___y_5745_);
lean_dec_ref(v___y_5737_);
v___y_5616_ = v___y_5727_;
v___y_5617_ = v___y_5728_;
v___y_5618_ = v___y_5729_;
v___y_5619_ = v___y_5731_;
v___y_5620_ = v___y_5730_;
v___y_5621_ = v___y_5732_;
v___y_5622_ = v___y_5734_;
v___y_5623_ = v___y_5733_;
v___y_5624_ = v___y_5750_;
v___y_5625_ = v___y_5742_;
v_forIn_5626_ = v___x_5759_;
v___y_5627_ = v___y_5741_;
v___y_5628_ = v___y_5738_;
v___y_5629_ = v___y_5739_;
v___y_5630_ = v___y_5753_;
v___y_5631_ = v___y_5743_;
v___y_5632_ = v___y_5752_;
v___y_5633_ = v___y_5740_;
goto v___jp_5615_;
}
}
}
else
{
lean_dec_ref(v___y_5754_);
lean_dec(v___y_5751_);
lean_dec_ref(v___y_5750_);
lean_dec_ref(v___y_5749_);
lean_dec(v___y_5748_);
lean_dec_ref(v___y_5747_);
lean_dec(v___y_5746_);
lean_dec_ref(v___y_5745_);
lean_dec_ref(v___y_5744_);
lean_dec(v___y_5742_);
lean_dec_ref(v___y_5737_);
lean_dec(v___y_5734_);
lean_dec_ref(v___y_5733_);
lean_dec_ref(v___y_5731_);
lean_dec_ref(v___y_5730_);
lean_dec(v___y_5729_);
lean_dec_ref(v___y_5728_);
struct lean_results_1 _res = {v___y_5757_, v___y_5758_};
return _res;
}
}
v___jp_5760_:
{
lean_object* v___x_5791_; lean_object* v___x_5792_; lean_object* v___x_5793_; lean_object* v___x_5794_; 
v___x_5791_ = l_Lean_TSyntax_getId(v___y_5790_);
lean_dec(v___y_5790_);
v___x_5792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5792_, 0, v___x_5791_);
lean_ctor_set(v___x_5792_, 1, v___y_5778_);
v___x_5793_ = lean_mk_empty_array_with_capacity(v___x_5606_);
v___x_5794_ = lean_array_push(v___x_5793_, v___x_5792_);
v___y_5727_ = v___y_5761_;
v___y_5728_ = v___y_5762_;
v___y_5729_ = v___y_5763_;
v___y_5730_ = v___y_5765_;
v___y_5731_ = v___y_5764_;
v___y_5732_ = v___y_5766_;
v___y_5733_ = v___y_5768_;
v___y_5734_ = v___y_5767_;
v___y_5735_ = v___y_5769_;
v___y_5736_ = v___y_5770_;
v___y_5737_ = v___y_5771_;
v___y_5738_ = v___y_5772_;
v___y_5739_ = v___y_5773_;
v___y_5740_ = v___y_5774_;
v___y_5741_ = v___y_5775_;
v___y_5742_ = v___y_5776_;
v___y_5743_ = v___y_5777_;
v___y_5744_ = v___y_5779_;
v___y_5745_ = v___y_5781_;
v___y_5746_ = v___y_5780_;
v___y_5747_ = v___y_5782_;
v___y_5748_ = v___y_5783_;
v___y_5749_ = v___y_5785_;
v___y_5750_ = v___y_5784_;
v___y_5751_ = v___y_5786_;
v___y_5752_ = v___y_5787_;
v___y_5753_ = v___y_5788_;
v___y_5754_ = v___y_5789_;
v___y_5755_ = v___x_5794_;
goto v___jp_5726_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_elabDoFor___boxed(lean_object* v_stx_6215_, lean_object* v_dec_6216_, lean_object* v_a_6217_, lean_object* v_a_6218_, lean_object* v_a_6219_, lean_object* v_a_6220_, lean_object* v_a_6221_, lean_object* v_a_6222_, lean_object* v_a_6223_, lean_object* v_a_6224_){
_start:
{
lean_object* v_res_6225_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_elabDoFor(v_stx_6215_, v_dec_6216_, v_a_6217_, v_a_6218_, v_a_6219_, v_a_6220_, v_a_6221_, v_a_6222_, v_a_6223_);
v_res_6225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6225_, 0, _res.v0);
}
lean_dec(v_a_6223_);
lean_dec_ref(v_a_6222_);
lean_dec(v_a_6221_);
lean_dec_ref(v_a_6220_);
lean_dec(v_a_6219_);
lean_dec_ref(v_a_6218_);
lean_dec_ref(v_a_6217_);
return v_res_6225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1(lean_object* v_00_u03b1_6226_, lean_object* v_msg_6227_, lean_object* v___y_6228_, lean_object* v___y_6229_, lean_object* v___y_6230_, lean_object* v___y_6231_, lean_object* v___y_6232_, lean_object* v___y_6233_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___redArg(v_msg_6227_, v___y_6228_, v___y_6229_, v___y_6230_, v___y_6231_, v___y_6232_, v___y_6233_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1___boxed(lean_object* v_00_u03b1_6237_, lean_object* v_msg_6238_, lean_object* v___y_6239_, lean_object* v___y_6240_, lean_object* v___y_6241_, lean_object* v___y_6242_, lean_object* v___y_6243_, lean_object* v___y_6244_, lean_object* v___y_6245_){
_start:
{
lean_object* v_res_6246_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1(v_00_u03b1_6237_, v_msg_6238_, v___y_6239_, v___y_6240_, v___y_6241_, v___y_6242_, v___y_6243_, v___y_6244_);
v_res_6246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6246_, 0, _res.v0);
}
lean_dec(v___y_6244_);
lean_dec_ref(v___y_6243_);
lean_dec(v___y_6242_);
lean_dec_ref(v___y_6241_);
lean_dec(v___y_6240_);
lean_dec_ref(v___y_6239_);
return v_res_6246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3(lean_object* v_00_u03b1_6247_, lean_object* v_name_6248_, lean_object* v_type_6249_, lean_object* v_k_6250_, lean_object* v___y_6251_, lean_object* v___y_6252_, lean_object* v___y_6253_, lean_object* v___y_6254_, lean_object* v___y_6255_, lean_object* v___y_6256_, lean_object* v___y_6257_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___redArg(v_name_6248_, v_type_6249_, v_k_6250_, v___y_6251_, v___y_6252_, v___y_6253_, v___y_6254_, v___y_6255_, v___y_6256_, v___y_6257_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3___boxed(lean_object* v_00_u03b1_6261_, lean_object* v_name_6262_, lean_object* v_type_6263_, lean_object* v_k_6264_, lean_object* v___y_6265_, lean_object* v___y_6266_, lean_object* v___y_6267_, lean_object* v___y_6268_, lean_object* v___y_6269_, lean_object* v___y_6270_, lean_object* v___y_6271_, lean_object* v___y_6272_){
_start:
{
lean_object* v_res_6273_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Elab_Do_elabDoFor_spec__3(v_00_u03b1_6261_, v_name_6262_, v_type_6263_, v_k_6264_, v___y_6265_, v___y_6266_, v___y_6267_, v___y_6268_, v___y_6269_, v___y_6270_, v___y_6271_);
v_res_6273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6273_, 0, _res.v0);
}
lean_dec(v___y_6271_);
lean_dec_ref(v___y_6270_);
lean_dec(v___y_6269_);
lean_dec_ref(v___y_6268_);
lean_dec(v___y_6267_);
lean_dec_ref(v___y_6266_);
lean_dec_ref(v___y_6265_);
return v_res_6273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1(lean_object* v_msgData_6274_, lean_object* v_macroStack_6275_, lean_object* v___y_6276_, lean_object* v___y_6277_, lean_object* v___y_6278_, lean_object* v___y_6279_, lean_object* v___y_6280_, lean_object* v___y_6281_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___redArg(v_msgData_6274_, v_macroStack_6275_, v___y_6280_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1___boxed(lean_object* v_msgData_6285_, lean_object* v_macroStack_6286_, lean_object* v___y_6287_, lean_object* v___y_6288_, lean_object* v___y_6289_, lean_object* v___y_6290_, lean_object* v___y_6291_, lean_object* v___y_6292_, lean_object* v___y_6293_){
_start:
{
lean_object* v_res_6294_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Do_elabDoFor_spec__1_spec__1(v_msgData_6285_, v_macroStack_6286_, v___y_6287_, v___y_6288_, v___y_6289_, v___y_6290_, v___y_6291_, v___y_6292_);
v_res_6294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6294_, 0, _res.v0);
}
lean_dec(v___y_6292_);
lean_dec_ref(v___y_6291_);
lean_dec(v___y_6290_);
lean_dec_ref(v___y_6289_);
lean_dec(v___y_6288_);
lean_dec_ref(v___y_6287_);
return v_res_6294_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15(lean_object* v_ref_6295_, lean_object* v_msgData_6296_, uint8_t v_severity_6297_, uint8_t v_isSilent_6298_, lean_object* v___y_6299_, lean_object* v___y_6300_, lean_object* v___y_6301_, lean_object* v___y_6302_, lean_object* v___y_6303_, lean_object* v___y_6304_, lean_object* v___y_6305_){
_start:
{
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___redArg(v_ref_6295_, v_msgData_6296_, v_severity_6297_, v_isSilent_6298_, v___y_6302_, v___y_6303_, v___y_6304_, v___y_6305_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15___boxed(lean_object* v_ref_6309_, lean_object* v_msgData_6310_, lean_object* v_severity_6311_, lean_object* v_isSilent_6312_, lean_object* v___y_6313_, lean_object* v___y_6314_, lean_object* v___y_6315_, lean_object* v___y_6316_, lean_object* v___y_6317_, lean_object* v___y_6318_, lean_object* v___y_6319_, lean_object* v___y_6320_){
_start:
{
uint8_t v_severity_boxed_6321_; uint8_t v_isSilent_boxed_6322_; lean_object* v_res_6323_; 
v_severity_boxed_6321_ = lean_unbox(v_severity_6311_);
v_isSilent_boxed_6322_ = lean_unbox(v_isSilent_6312_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_Do_warnIntrinsicExperimental___at___00Lean_Elab_Do_elabDoFor_spec__8_spec__12_spec__15(v_ref_6309_, v_msgData_6310_, v_severity_boxed_6321_, v_isSilent_boxed_6322_, v___y_6313_, v___y_6314_, v___y_6315_, v___y_6316_, v___y_6317_, v___y_6318_, v___y_6319_);
v_res_6323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6323_, 0, _res.v0);
}
lean_dec(v___y_6319_);
lean_dec_ref(v___y_6318_);
lean_dec(v___y_6317_);
lean_dec_ref(v___y_6316_);
lean_dec(v___y_6315_);
lean_dec_ref(v___y_6314_);
lean_dec_ref(v___y_6313_);
lean_dec(v_ref_6309_);
return v_res_6323_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1(){
_start:
{
lean_object* v___x_6331_; lean_object* v___x_6332_; lean_object* v___x_6333_; lean_object* v___x_6334_; 
v___x_6331_ = l_Lean_Elab_Do_doElemElabAttribute;
v___x_6332_ = ((lean_object*)(l_Lean_Elab_Do_expandDoFor___closed__1));
v___x_6333_ = ((lean_object*)(l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___closed__1));
v___x_6334_ = lean_alloc_closure((void*)(l_Lean_Elab_Do_elabDoFor___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_6331_, v___x_6332_, v___x_6333_, v___x_6334_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___boxed(lean_object* v_a_6337_){
_start:
{
lean_object* v_res_6338_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1();
v_res_6338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6338_, 0, _res.v0);
}
return v_res_6338_;
}
}
lean_object* runtime_initialize_Lean_Elab_BuiltinDo_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_ProdN(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_BuiltinDo_For(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_BuiltinDo_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_expandDoFor___regBuiltin_Lean_Elab_Do_expandDoFor__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_BuiltinDo_For_0__Lean_Elab_Do_elabDoFor___regBuiltin_Lean_Elab_Do_elabDoFor__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_Data_Erased(uint8_t builtin);
lean_object* runtime_initialize_Lean_Parser_Do(uint8_t builtin);
lean_object* runtime_initialize_Std_WP_Gadget_ForIn(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_BuiltinDo_For(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_Data_Erased(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_WP_Gadget_ForIn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Erased(uint8_t builtin);
lean_object* initialize_Lean_Elab_BuiltinDo_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Do(uint8_t builtin);
lean_object* initialize_Std_WP_Gadget_ForIn(uint8_t builtin);
lean_object* initialize_Init_Control_Do(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Lean_Meta_ProdN(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_BuiltinDo_For(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Erased(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_BuiltinDo_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_WP_Gadget_ForIn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_ProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_BuiltinDo_For(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_BuiltinDo_For(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_BuiltinDo_For(builtin);
}
#ifdef __cplusplus
}
#endif
