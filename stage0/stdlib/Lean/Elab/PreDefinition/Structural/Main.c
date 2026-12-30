// Lean compiler output
// Module: Lean.Elab.PreDefinition.Structural.Main
// Imports: public import Lean.Elab.PreDefinition.Mutual public import Lean.Elab.PreDefinition.Structural.FindRecArg public import Lean.Elab.PreDefinition.Structural.Preprocess public import Lean.Elab.PreDefinition.Structural.BRecOn public import Lean.Elab.PreDefinition.Structural.IndPred public import Lean.Elab.PreDefinition.Structural.Eqns public import Lean.Elab.PreDefinition.Structural.SmartUnfolding public import Lean.Meta.Tactic.TryThis import Lean.Meta.IndPredBelow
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_FixedParamPerm_buildArgs___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVarOf(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_array_uget(lean_object*, size_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Elab_addAsAxiom___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_PProdN_mkLambdas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_withEnv___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
struct lean_results_1 l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l_Lean_LocalContext_erase(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Elab_Structural_RecArgInfo_indicesAndRecArgPos(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Elab_Structural_instReprRecArgInfo_repr___redArg(lean_object*);
lean_object* l_Std_Format_fill(lean_object*);
extern lean_object* l_Lean_Elab_Structural_instInhabitedRecArgInfo_default;
extern lean_object* l_Lean_Elab_instInhabitedPreDefinition_default;
struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_InductiveVal_numTypeFormers(lean_object*);
lean_object* l_Array_range(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Nat_blt___boxed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_IndPredBelow_usesIndPredBelow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_inferArgumentTypesN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_Positions_numIndices(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
struct lean_results_1 l_Lean_Elab_eraseRecAppSyntaxExpr(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ensureNoRecFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_letToHave(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t l_Lean_getMaxHeight(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_setDefHeightOverride(lean_object*, lean_object*, uint32_t);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_mkBRecOnF___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_mkIndPredBRecOnF___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnConst(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_inferBRecOnFTypes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_mkBRecOnMotive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_mkIndPredBRecOnMotive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_withFunTypes___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_Elab_addNonRec(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_FixedParamPerms_erase(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Structural_findRecArgCandidates___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_tryCandidates___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_TerminationMeasure_delab(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_MessageData_nil;
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_addSmartUnfoldingDef(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_DefKind_isTheorem(uint8_t);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_abstractNestedProofs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_registerEqnsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveEqnAffectingOptions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_eraseRecAppSyntax(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Structural_preprocess(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_addAsAxiom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_getFixedParamPerms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_addAndCompilePartialRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_applyAttributesOf(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Meta_mapErrorImp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__0___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__13(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__3;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__4;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__5;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed__const__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11_spec__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_f"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 65, 185, 154, 193, 83, 240, 170)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__15(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__0;
static const lean_closure_object l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__1 = (const lean_object*)&l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__2 = (const lean_object*)&l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__3 = (const lean_object*)&l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__4 = (const lean_object*)&l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__13(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Elab.PreDefinition.Structural.Basic"};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Elab.Structural.Positions.mapMwith"};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__1_value;
static const lean_string_object l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "assertion violation: positions.size = ys.size\n  "};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__3;
static const lean_string_object l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "assertion violation: positions.numIndices = xs.size\n  "};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__5;
static const lean_array_object l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__2;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "packedFArgs: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__4;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "FArgs: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__6;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "FTypes: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__8;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "funTypes: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__9 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__9_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__10;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ", motives: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__11 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__12;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2(lean_object*, lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__3(lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__23(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__1;
static const lean_string_object l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__2 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__11(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__7(lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Lean.Elab.Structural.Positions.groupAndSort"};
static const lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__0_value;
static const lean_string_object l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "assertion violation: Array.range xs.size == positions.flatten.qsort Nat.blt\n  "};
static const lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__1 = (const lean_object*)&l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__2;
static const lean_closure_object l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_blt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__3 = (const lean_object*)&l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__3_value;
static const lean_array_object l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__4 = (const lean_object*)&l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_PProdN_mkLambdas___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__1_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__2_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__3_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structural"};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__4 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__2_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__3_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__4_value),LEAN_SCALAR_PTR_LITERAL(117, 73, 239, 7, 229, 151, 237, 199)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5_value;
static const lean_closure_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5_value)} };
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__6 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__6_value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "assignments of type formers of "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__8;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " to functions: "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__9 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__9_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__12(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9_spec__11(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__11(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14_spec__17_spec__21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14_spec__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14(lean_object*, lean_object*);
static const lean_string_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__0 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__0_value;
static const lean_string_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__1 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__1_value;
static const lean_ctor_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__1_value)}};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__2 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__2_value;
static const lean_ctor_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__2_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__3 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__3_value;
static const lean_string_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__4 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__4_value;
static lean_once_cell_t l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__5;
static lean_once_cell_t l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__6;
static const lean_ctor_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__0_value)}};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__7 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__7_value;
static const lean_ctor_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__4_value)}};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__8 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__8_value;
static const lean_string_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "#[]"};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__9 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__9_value;
static const lean_ctor_object l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__9_value)}};
static const lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__10 = (const lean_object*)&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__10_value;
LEAN_EXPORT lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__11(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "its type is an inductive datatype and the datatype parameter"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "\ndepends on the function parameter"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 137, .m_capacity = 137, .m_length = 136, .m_data = "\nwhich cannot be fixed as it is an index or depends on an index, and indices cannot be fixed parameters when using structural recursion."};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__0;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "New recArgInfos "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__2;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Reduced fixed params from "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__4;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " to "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__5_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__6;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ", erasing "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__7_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__8;
static const lean_string_object l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Trying argument set "};
static const lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__9_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0(size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__2(size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__15(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_reportTermMeasure___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_reportTermMeasure___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_reportTermMeasure___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_reportTermMeasure___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Structural_reportTermMeasure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Structural_reportTermMeasure___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Structural_reportTermMeasure___closed__0 = (const lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__0_value;
static const lean_string_object l_Lean_Elab_Structural_reportTermMeasure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Structural_reportTermMeasure___closed__1 = (const lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__1_value;
static const lean_string_object l_Lean_Elab_Structural_reportTermMeasure___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Structural_reportTermMeasure___closed__2 = (const lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__2_value;
static const lean_string_object l_Lean_Elab_Structural_reportTermMeasure___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Termination"};
static const lean_object* l_Lean_Elab_Structural_reportTermMeasure___closed__3 = (const lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__3_value;
static const lean_string_object l_Lean_Elab_Structural_reportTermMeasure___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "terminationBy"};
static const lean_object* l_Lean_Elab_Structural_reportTermMeasure___closed__4 = (const lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Structural_reportTermMeasure___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Structural_reportTermMeasure___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__2_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Structural_reportTermMeasure___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__5_value_aux_1),((lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__3_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l_Lean_Elab_Structural_reportTermMeasure___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__4_value),LEAN_SCALAR_PTR_LITERAL(20, 221, 175, 114, 26, 111, 13, 165)}};
static const lean_object* l_Lean_Elab_Structural_reportTermMeasure___closed__5 = (const lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__5_value;
static const lean_string_object l_Lean_Elab_Structural_reportTermMeasure___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Try this:"};
static const lean_object* l_Lean_Elab_Structural_reportTermMeasure___closed__6 = (const lean_object*)&l_Lean_Elab_Structural_reportTermMeasure___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_reportTermMeasure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_reportTermMeasure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "structural recursion failed, produced type incorrect term"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__1;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_structuralRecursion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_structuralRecursion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__0(lean_object* v_k_1_, lean_object* v_____r_2_){
_start:
{
lean_inc(v_k_1_);
return v_k_1_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__0___boxed(lean_object* v_k_3_, lean_object* v_____r_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__0(v_k_3_, v_____r_4_);
lean_dec(v_k_3_);
return v_res_5_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__1(lean_object* v_inst_6_, lean_object* v_inst_7_, lean_object* v_inst_8_, lean_object* v___x_9_, lean_object* v_____do__lift_10_){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_11_ = l_Lean_Environment_unlockAsync(v_____do__lift_10_);
v___x_12_ = l_Lean_withEnv___redArg(v_inst_6_, v_inst_7_, v_inst_8_, v___x_11_, v___x_9_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__2(lean_object* v_inst_13_, lean_object* v_x_14_, lean_object* v___y_15_){
_start:
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_alloc_closure((void*)(l_Lean_Elab_addAsAxiom___boxed), 6, 1);
lean_closure_set(v___x_16_, 0, v___y_15_);
v___x_17_ = lean_apply_2(v_inst_13_, lean_box(0), v___x_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg(lean_object* v_inst_18_, lean_object* v_inst_19_, lean_object* v_inst_20_, lean_object* v_inst_21_, lean_object* v_preDefs_22_, lean_object* v_k_23_){
_start:
{
lean_object* v_toApplicative_24_; lean_object* v_toBind_25_; lean_object* v_toPure_26_; lean_object* v___f_27_; lean_object* v___y_29_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; uint8_t v___x_37_; 
v_toApplicative_24_ = lean_ctor_get(v_inst_18_, 0);
v_toBind_25_ = lean_ctor_get(v_inst_18_, 1);
lean_inc(v_toBind_25_);
v_toPure_26_ = lean_ctor_get(v_toApplicative_24_, 1);
v___f_27_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_27_, 0, v_k_23_);
v___x_34_ = lean_unsigned_to_nat(0u);
v___x_35_ = lean_array_get_size(v_preDefs_22_);
v___x_36_ = lean_box(0);
v___x_37_ = lean_nat_dec_lt(v___x_34_, v___x_35_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; 
lean_dec_ref(v_preDefs_22_);
lean_dec(v_inst_19_);
lean_inc(v_toPure_26_);
v___x_38_ = lean_apply_2(v_toPure_26_, lean_box(0), v___x_36_);
v___y_29_ = v___x_38_;
goto v___jp_28_;
}
else
{
lean_object* v___f_39_; size_t v___x_40_; size_t v___x_41_; lean_object* v___x_42_; 
v___f_39_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__2), 3, 1);
lean_closure_set(v___f_39_, 0, v_inst_19_);
v___x_40_ = ((size_t)0ULL);
v___x_41_ = lean_usize_of_nat(v___x_35_);
lean_inc_ref(v_inst_18_);
v___x_42_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_18_, v___f_39_, v_preDefs_22_, v___x_40_, v___x_41_, v___x_36_);
v___y_29_ = v___x_42_;
goto v___jp_28_;
}
v___jp_28_:
{
lean_object* v_getEnv_30_; lean_object* v___x_31_; lean_object* v___f_32_; lean_object* v___x_33_; 
v_getEnv_30_ = lean_ctor_get(v_inst_20_, 0);
lean_inc(v_getEnv_30_);
lean_inc(v_toBind_25_);
v___x_31_ = lean_apply_4(v_toBind_25_, lean_box(0), lean_box(0), v___y_29_, v___f_27_);
v___f_32_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg___lam__1), 5, 4);
lean_closure_set(v___f_32_, 0, v_inst_18_);
lean_closure_set(v___f_32_, 1, v_inst_21_);
lean_closure_set(v___f_32_, 2, v_inst_20_);
lean_closure_set(v___f_32_, 3, v___x_31_);
v___x_33_ = lean_apply_4(v_toBind_25_, lean_box(0), lean_box(0), v_getEnv_30_, v___f_32_);
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms(lean_object* v_n_43_, lean_object* v_00_u03b1_44_, lean_object* v_inst_45_, lean_object* v_inst_46_, lean_object* v_inst_47_, lean_object* v_inst_48_, lean_object* v_preDefs_49_, lean_object* v_k_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___redArg(v_inst_45_, v_inst_46_, v_inst_47_, v_inst_48_, v_preDefs_49_, v_k_50_);
return v___x_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg___lam__0(lean_object* v_k_52_, lean_object* v_b_53_, lean_object* v_c_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_){
_start:
{
lean_object* v___x_60_; 
lean_inc(v___y_58_);
lean_inc_ref(v___y_57_);
lean_inc(v___y_56_);
lean_inc_ref(v___y_55_);
v___x_60_ = lean_apply_7(v_k_52_, v_b_53_, v_c_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_60_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_60_);
lean_dec_ref(v___x_60_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg___lam__0___boxed(lean_object* v_k_61_, lean_object* v_b_62_, lean_object* v_c_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_){
_start:
{
lean_object* v_res_69_; 
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg___lam__0(v_k_61_, v_b_62_, v_c_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v___y_67_);
lean_dec_ref(v___y_66_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg(lean_object* v_e_70_, lean_object* v_k_71_, uint8_t v_cleanupAnnotations_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
lean_object* v___f_78_; uint8_t v___x_79_; uint8_t v___x_80_; lean_object* v___x_81_; lean_object* v___y_82_; uint8_t v___y_83_; 
v___f_78_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_78_, 0, v_k_71_);
v___x_79_ = 1;
v___x_80_ = 0;
v___x_81_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_70_, v___x_79_, v___x_80_, v___x_79_, v___x_80_, v___x_81_, v___f_78_, v_cleanupAnnotations_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
uint8_t v_tag_84_; 
v_tag_84_ = 0;
struct lean_results_1 _res = {v___y_82_, v_tag_84_};
return _res;
}
else
{
uint8_t v_tag_85_; 
v_tag_85_ = 1;
struct lean_results_1 _res = {v___y_82_, v_tag_85_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg___boxed(lean_object* v_e_86_, lean_object* v_k_87_, lean_object* v_cleanupAnnotations_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_94_; lean_object* v_res_95_; 
v_cleanupAnnotations_boxed_94_ = lean_unbox(v_cleanupAnnotations_88_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg(v_e_86_, v_k_87_, v_cleanupAnnotations_boxed_94_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
v_res_95_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_95_, 0, _res.v0);
}
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
return v_res_95_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1(lean_object* v_00_u03b1_96_, lean_object* v_e_97_, lean_object* v_k_98_, uint8_t v_cleanupAnnotations_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_){
_start:
{
return l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg(v_e_97_, v_k_98_, v_cleanupAnnotations_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___boxed(lean_object* v_00_u03b1_107_, lean_object* v_e_108_, lean_object* v_k_109_, lean_object* v_cleanupAnnotations_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_116_; lean_object* v_res_117_; 
v_cleanupAnnotations_boxed_116_ = lean_unbox(v_cleanupAnnotations_110_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1(v_00_u03b1_107_, v_e_108_, v_k_109_, v_cleanupAnnotations_boxed_116_, v___y_111_, v___y_112_, v___y_113_, v___y_114_);
v_res_117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_117_, 0, _res.v0);
}
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
return v_res_117_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0(void){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_118_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__1(void){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0);
v___x_120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_120_, 0, v___x_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg(){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__1);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___boxed(lean_object* v___dummy_123_){
_start:
{
lean_object* v_res_124_; 
v_res_124_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg();
return v_res_124_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0(void){
_start:
{
lean_object* v___x_125_; 
v___x_125_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg();
return v___x_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18(lean_object* v_00_u03b2_126_){
_start:
{
lean_object* v___x_127_; 
v___x_127_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__0(lean_object* v_x_128_){
_start:
{
lean_object* v_indIdx_129_; 
v_indIdx_129_ = lean_ctor_get(v_x_128_, 5);
lean_inc(v_indIdx_129_);
return v_indIdx_129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__0___boxed(lean_object* v_x_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__0(v_x_130_);
lean_dec_ref(v_x_130_);
return v_res_131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1(lean_object* v___x_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
lean_object* v_toCold_141_; lean_object* v_options_142_; uint8_t v_hasTrace_143_; 
v_toCold_141_ = lean_ctor_get(v___y_138_, 0);
v_options_142_ = lean_ctor_get(v_toCold_141_, 2);
v_hasTrace_143_ = lean_ctor_get_uint8(v_options_142_, sizeof(void*)*1);
if (v_hasTrace_143_ == 0)
{
uint8_t v_tag_144_; lean_object* v___x_145_; 
lean_dec(v___x_135_);
v_tag_144_ = 0;
v___x_145_ = lean_box(v_hasTrace_143_);
struct lean_results_1 _res = {v___x_145_, v_tag_144_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_146_; lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; uint8_t v_tag_150_; lean_object* v___x_151_; 
v_inheritedTraceOptions_146_ = lean_ctor_get(v_toCold_141_, 11);
v___x_147_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__1));
v___x_148_ = l_Lean_Name_append(v___x_147_, v___x_135_);
v___x_149_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_146_, v_options_142_, v___x_148_);
lean_dec(v___x_148_);
v_tag_150_ = 0;
v___x_151_ = lean_box(v___x_149_);
struct lean_results_1 _res = {v___x_151_, v_tag_150_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___boxed(lean_object* v___x_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1(v___x_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
return v_res_158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__13(lean_object* v_as_159_, size_t v_i_160_, size_t v_stop_161_, lean_object* v_b_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
uint8_t v___x_168_; 
v___x_168_ = lean_usize_dec_eq(v_i_160_, v_stop_161_);
if (v___x_168_ == 0)
{
lean_object* v___x_19274__overap_169_; lean_object* v___x_170_; 
v___x_19274__overap_169_ = lean_array_uget_borrowed(v_as_159_, v_i_160_);
lean_inc(v___x_19274__overap_169_);
lean_inc(v___y_166_);
lean_inc_ref(v___y_165_);
lean_inc(v___y_164_);
lean_inc_ref(v___y_163_);
v___x_170_ = lean_apply_5(v___x_19274__overap_169_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, lean_box(0));
if (lean_ptr_tag(v___x_170_) == 0)
{
lean_object* v_a_171_; size_t v___x_172_; size_t v___x_173_; 
v_a_171_ = lean_ctor_get(v___x_170_, 0);
lean_inc(v_a_171_);
lean_dec_ref_known(v___x_170_, 1);
v___x_172_ = ((size_t)1ULL);
v___x_173_ = lean_usize_add(v_i_160_, v___x_172_);
v_i_160_ = v___x_173_;
v_b_162_ = v_a_171_;
goto _start;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_170_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_170_);
lean_dec_ref(v___x_170_);
return _res;
}
}
else
{
uint8_t v_tag_176_; 
v_tag_176_ = 0;
struct lean_results_1 _res = {v_b_162_, v_tag_176_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__13___boxed(lean_object* v_as_177_, lean_object* v_i_178_, lean_object* v_stop_179_, lean_object* v_b_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
size_t v_i_boxed_186_; size_t v_stop_boxed_187_; lean_object* v_res_188_; 
v_i_boxed_186_ = lean_unbox_usize(v_i_178_);
lean_dec(v_i_178_);
v_stop_boxed_187_ = lean_unbox_usize(v_stop_179_);
lean_dec(v_stop_179_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__13(v_as_177_, v_i_boxed_186_, v_stop_boxed_187_, v_b_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_);
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
lean_dec_ref(v_as_177_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___redArg(lean_object* v_as_189_, size_t v_i_190_, size_t v_stop_191_, lean_object* v_b_192_, lean_object* v___y_193_, lean_object* v___y_194_){
_start:
{
uint8_t v___x_196_; 
v___x_196_ = lean_usize_dec_eq(v_i_190_, v_stop_191_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; lean_object* v___y_198_; uint8_t v___y_199_; 
v___x_197_ = lean_array_uget_borrowed(v_as_189_, v_i_190_);
lean_inc(v___x_197_);
{
struct lean_results_1 _res = l_Lean_Elab_addAsAxiom___redArg(v___x_197_, v___y_193_, v___y_194_);
v___y_198_ = _res.v0;
v___y_199_ = _res.v1;
}
if (v___y_199_ == 0)
{
size_t v___x_200_; size_t v___x_201_; 
v___x_200_ = ((size_t)1ULL);
v___x_201_ = lean_usize_add(v_i_190_, v___x_200_);
v_i_190_ = v___x_201_;
v_b_192_ = v___y_198_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_198_, v___y_199_};
return _res;
}
}
else
{
uint8_t v_tag_204_; 
v_tag_204_ = 0;
struct lean_results_1 _res = {v_b_192_, v_tag_204_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___redArg___boxed(lean_object* v_as_205_, lean_object* v_i_206_, lean_object* v_stop_207_, lean_object* v_b_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
size_t v_i_boxed_212_; size_t v_stop_boxed_213_; lean_object* v_res_214_; 
v_i_boxed_212_ = lean_unbox_usize(v_i_206_);
lean_dec(v_i_206_);
v_stop_boxed_213_ = lean_unbox_usize(v_stop_207_);
lean_dec(v_stop_207_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___redArg(v_as_205_, v_i_boxed_212_, v_stop_boxed_213_, v_b_208_, v___y_209_, v___y_210_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
lean_dec_ref(v_as_205_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24(lean_object* v_as_215_, size_t v_i_216_, size_t v_stop_217_, lean_object* v_b_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___redArg(v_as_215_, v_i_216_, v_stop_217_, v_b_218_, v___y_221_, v___y_222_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___boxed(lean_object* v_as_226_, lean_object* v_i_227_, lean_object* v_stop_228_, lean_object* v_b_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
size_t v_i_boxed_235_; size_t v_stop_boxed_236_; lean_object* v_res_237_; 
v_i_boxed_235_ = lean_unbox_usize(v_i_227_);
lean_dec(v_i_227_);
v_stop_boxed_236_ = lean_unbox_usize(v_stop_228_);
lean_dec(v_stop_228_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24(v_as_226_, v_i_boxed_235_, v_stop_boxed_236_, v_b_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec_ref(v_as_226_);
return v_res_237_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg___closed__0(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0);
v___x_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg(){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg___closed__0);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg___boxed(lean_object* v___dummy_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg();
return v_res_243_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0(void){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_244_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___redArg___closed__0);
v___x_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
return v___x_245_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1(void){
_start:
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0);
v___x_247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_246_);
lean_ctor_set(v___x_247_, 1, v___x_246_);
return v___x_247_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2(void){
_start:
{
lean_object* v___x_248_; 
v___x_248_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30___redArg();
return v___x_248_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__3(void){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0);
v___x_250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_250_, 0, v___x_249_);
lean_ctor_set(v___x_250_, 1, v___x_249_);
return v___x_250_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__4(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0);
v___x_253_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_253_, 0, v___x_252_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
lean_ctor_set(v___x_253_, 2, v___x_251_);
return v___x_253_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__5(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0);
v___x_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
lean_ctor_set(v___x_255_, 1, v___x_254_);
return v___x_255_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6(void){
_start:
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_256_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__18___closed__0);
v___x_257_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__5, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__5);
v___x_258_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__4, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__4);
v___x_259_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__3, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__3);
v___x_260_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__0);
v___x_261_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2);
v___x_262_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_262_, 0, v___x_261_);
lean_ctor_set(v___x_262_, 1, v___x_260_);
lean_ctor_set(v___x_262_, 2, v___x_259_);
lean_ctor_set(v___x_262_, 3, v___x_260_);
lean_ctor_set(v___x_262_, 4, v___x_260_);
lean_ctor_set(v___x_262_, 5, v___x_260_);
lean_ctor_set(v___x_262_, 6, v___x_258_);
lean_ctor_set(v___x_262_, 7, v___x_257_);
lean_ctor_set(v___x_262_, 8, v___x_256_);
return v___x_262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg(lean_object* v_env_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v___x_267_; lean_object* v_nextMacroScope_268_; lean_object* v_ngen_269_; lean_object* v_auxDeclNGen_270_; lean_object* v_traceState_271_; lean_object* v_recordedDeps_272_; lean_object* v_messages_273_; lean_object* v_infoState_274_; lean_object* v_snapshotTasks_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_301_; 
v___x_267_ = lean_st_ref_take(v___y_265_);
v_nextMacroScope_268_ = lean_ctor_get(v___x_267_, 1);
v_ngen_269_ = lean_ctor_get(v___x_267_, 2);
v_auxDeclNGen_270_ = lean_ctor_get(v___x_267_, 3);
v_traceState_271_ = lean_ctor_get(v___x_267_, 4);
v_recordedDeps_272_ = lean_ctor_get(v___x_267_, 6);
v_messages_273_ = lean_ctor_get(v___x_267_, 7);
v_infoState_274_ = lean_ctor_get(v___x_267_, 8);
v_snapshotTasks_275_ = lean_ctor_get(v___x_267_, 9);
v_isSharedCheck_301_ = !lean_is_exclusive(v___x_267_);
if (v_isSharedCheck_301_ == 0)
{
lean_object* v_unused_302_; lean_object* v_unused_303_; 
v_unused_302_ = lean_ctor_get(v___x_267_, 5);
lean_dec(v_unused_302_);
v_unused_303_ = lean_ctor_get(v___x_267_, 0);
lean_dec(v_unused_303_);
v___x_277_ = v___x_267_;
v_isShared_278_ = v_isSharedCheck_301_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_snapshotTasks_275_);
lean_inc(v_infoState_274_);
lean_inc(v_messages_273_);
lean_inc(v_recordedDeps_272_);
lean_inc(v_traceState_271_);
lean_inc(v_auxDeclNGen_270_);
lean_inc(v_ngen_269_);
lean_inc(v_nextMacroScope_268_);
lean_dec(v___x_267_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_301_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_279_; lean_object* v___x_281_; 
v___x_279_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 5, v___x_279_);
lean_ctor_set(v___x_277_, 0, v_env_263_);
v___x_281_ = v___x_277_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_300_; 
v_reuseFailAlloc_300_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_300_, 0, v_env_263_);
lean_ctor_set(v_reuseFailAlloc_300_, 1, v_nextMacroScope_268_);
lean_ctor_set(v_reuseFailAlloc_300_, 2, v_ngen_269_);
lean_ctor_set(v_reuseFailAlloc_300_, 3, v_auxDeclNGen_270_);
lean_ctor_set(v_reuseFailAlloc_300_, 4, v_traceState_271_);
lean_ctor_set(v_reuseFailAlloc_300_, 5, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_300_, 6, v_recordedDeps_272_);
lean_ctor_set(v_reuseFailAlloc_300_, 7, v_messages_273_);
lean_ctor_set(v_reuseFailAlloc_300_, 8, v_infoState_274_);
lean_ctor_set(v_reuseFailAlloc_300_, 9, v_snapshotTasks_275_);
v___x_281_ = v_reuseFailAlloc_300_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v_mctx_284_; lean_object* v_zetaDeltaFVarIds_285_; lean_object* v_postponed_286_; lean_object* v_diag_287_; lean_object* v___x_289_; uint8_t v_isShared_290_; uint8_t v_isSharedCheck_298_; 
v___x_282_ = lean_st_ref_put(v___y_265_, v___x_281_);
v___x_283_ = lean_st_ref_take(v___y_264_);
v_mctx_284_ = lean_ctor_get(v___x_283_, 0);
v_zetaDeltaFVarIds_285_ = lean_ctor_get(v___x_283_, 2);
v_postponed_286_ = lean_ctor_get(v___x_283_, 3);
v_diag_287_ = lean_ctor_get(v___x_283_, 4);
v_isSharedCheck_298_ = !lean_is_exclusive(v___x_283_);
if (v_isSharedCheck_298_ == 0)
{
lean_object* v_unused_299_; 
v_unused_299_ = lean_ctor_get(v___x_283_, 1);
lean_dec(v_unused_299_);
v___x_289_ = v___x_283_;
v_isShared_290_ = v_isSharedCheck_298_;
goto v_resetjp_288_;
}
else
{
lean_inc(v_diag_287_);
lean_inc(v_postponed_286_);
lean_inc(v_zetaDeltaFVarIds_285_);
lean_inc(v_mctx_284_);
lean_dec(v___x_283_);
v___x_289_ = lean_box(0);
v_isShared_290_ = v_isSharedCheck_298_;
goto v_resetjp_288_;
}
v_resetjp_288_:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_294_; 
v___x_291_ = lean_box(0);
v___x_292_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6);
if (v_isShared_290_ == 0)
{
lean_ctor_set(v___x_289_, 1, v___x_292_);
v___x_294_ = v___x_289_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_mctx_284_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v___x_292_);
lean_ctor_set(v_reuseFailAlloc_297_, 2, v_zetaDeltaFVarIds_285_);
lean_ctor_set(v_reuseFailAlloc_297_, 3, v_postponed_286_);
lean_ctor_set(v_reuseFailAlloc_297_, 4, v_diag_287_);
v___x_294_ = v_reuseFailAlloc_297_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
lean_object* v___x_295_; uint8_t v_tag_296_; 
v___x_295_ = lean_st_ref_put(v___y_264_, v___x_294_);
v_tag_296_ = 0;
struct lean_results_1 _res = {v___x_291_, v_tag_296_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___boxed(lean_object* v_env_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg(v_env_304_, v___y_305_, v___y_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v___y_306_);
lean_dec(v___y_305_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___redArg(lean_object* v_env_309_, lean_object* v_x_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
lean_object* v___x_316_; lean_object* v_env_317_; lean_object* v_a_319_; lean_object* v___y_323_; uint8_t v___y_324_; lean_object* v___x_325_; 
v___x_316_ = lean_st_ref_get(v___y_314_);
v_env_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc_ref(v_env_317_);
lean_dec(v___x_316_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg(v_env_309_, v___y_312_, v___y_314_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
lean_dec(v___y_323_);
lean_inc(v___y_314_);
lean_inc_ref(v___y_313_);
lean_inc(v___y_312_);
lean_inc_ref(v___y_311_);
v___x_325_ = lean_apply_5(v_x_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_, lean_box(0));
if (lean_ptr_tag(v___x_325_) == 0)
{
lean_object* v_a_326_; lean_object* v___y_327_; uint8_t v___y_328_; uint8_t v_tag_329_; 
v_a_326_ = lean_ctor_get(v___x_325_, 0);
lean_inc(v_a_326_);
lean_dec_ref_known(v___x_325_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg(v_env_317_, v___y_312_, v___y_314_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
lean_dec(v___y_327_);
v_tag_329_ = 0;
struct lean_results_1 _res = {v_a_326_, v_tag_329_};
return _res;
}
else
{
lean_object* v_a_330_; 
v_a_330_ = lean_ctor_get(v___x_325_, 0);
lean_inc(v_a_330_);
lean_dec_ref_known(v___x_325_, 1);
v_a_319_ = v_a_330_;
goto v___jp_318_;
}
v___jp_318_:
{
lean_object* v___y_320_; uint8_t v___y_321_; uint8_t v_tag_322_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg(v_env_317_, v___y_312_, v___y_314_);
v___y_320_ = _res.v0;
v___y_321_ = _res.v1;
}
lean_dec(v___y_320_);
v_tag_322_ = 1;
struct lean_results_1 _res = {v_a_319_, v_tag_322_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___redArg___boxed(lean_object* v_env_331_, lean_object* v_x_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v_res_338_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___redArg(v_env_331_, v_x_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_);
v_res_338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_338_, 0, _res.v0);
}
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
return v_res_338_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__1(lean_object* v___x_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
uint8_t v_tag_345_; 
v_tag_345_ = 0;
struct lean_results_1 _res = {v___x_339_, v_tag_345_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__1___boxed(lean_object* v___x_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__1(v___x_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
return v_res_352_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__0(lean_object* v___y_353_, lean_object* v_k_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_){
_start:
{
lean_object* v___x_360_; 
lean_inc(v___y_358_);
lean_inc_ref(v___y_357_);
lean_inc(v___y_356_);
lean_inc_ref(v___y_355_);
v___x_360_ = lean_apply_5(v___y_353_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, lean_box(0));
if (lean_ptr_tag(v___x_360_) == 0)
{
lean_object* v___x_361_; 
lean_dec_ref_known(v___x_360_, 1);
v___x_361_ = lean_apply_5(v_k_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_361_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_361_);
lean_dec_ref(v___x_361_);
return _res;
}
else
{
lean_object* v_a_362_; uint8_t v_tag_363_; 
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
lean_dec_ref(v_k_354_);
v_a_362_ = lean_ctor_get(v___x_360_, 0);
lean_inc(v_a_362_);
lean_dec_ref_known(v___x_360_, 1);
v_tag_363_ = 1;
struct lean_results_1 _res = {v_a_362_, v_tag_363_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__0___boxed(lean_object* v___y_364_, lean_object* v_k_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_){
_start:
{
lean_object* v_res_371_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__0(v___y_364_, v_k_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_);
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
return v_res_371_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(lean_object* v_preDefs_376_, lean_object* v_k_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
lean_object* v___y_384_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; uint8_t v___x_394_; 
v___x_391_ = lean_unsigned_to_nat(0u);
v___x_392_ = lean_array_get_size(v_preDefs_376_);
v___x_393_ = lean_box(0);
v___x_394_ = lean_nat_dec_lt(v___x_391_, v___x_392_);
if (v___x_394_ == 0)
{
lean_object* v___f_395_; 
lean_dec_ref(v_preDefs_376_);
v___f_395_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___closed__0));
v___y_384_ = v___f_395_;
goto v___jp_383_;
}
else
{
size_t v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_396_ = lean_usize_of_nat(v___x_392_);
v___x_397_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed__const__1));
v___x_398_ = lean_box_usize(v___x_396_);
v___x_399_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__24___boxed), 9, 4);
lean_closure_set(v___x_399_, 0, v_preDefs_376_);
lean_closure_set(v___x_399_, 1, v___x_397_);
lean_closure_set(v___x_399_, 2, v___x_398_);
lean_closure_set(v___x_399_, 3, v___x_393_);
v___y_384_ = v___x_399_;
goto v___jp_383_;
}
v___jp_383_:
{
lean_object* v___f_385_; lean_object* v___x_386_; lean_object* v_env_387_; lean_object* v___x_388_; 
v___f_385_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_385_, 0, v___y_384_);
lean_closure_set(v___f_385_, 1, v_k_377_);
v___x_386_ = lean_st_ref_get(v___y_381_);
v_env_387_ = lean_ctor_get(v___x_386_, 0);
lean_inc_ref(v_env_387_);
lean_dec(v___x_386_);
v___x_388_ = l_Lean_Environment_unlockAsync(v_env_387_);
return l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___redArg(v___x_388_, v___f_385_, v___y_378_, v___y_379_, v___y_380_, v___y_381_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed(lean_object* v_preDefs_400_, lean_object* v_k_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(v_preDefs_400_, v_k_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg(uint8_t v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_recArgInfos_413_, lean_object* v___x_414_, lean_object* v_preDefs_415_, lean_object* v_a_416_, size_t v_sz_417_, size_t v_i_418_, lean_object* v_bs_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_){
_start:
{
uint8_t v___x_425_; 
v___x_425_ = lean_usize_dec_lt(v_i_418_, v_sz_417_);
if (v___x_425_ == 0)
{
uint8_t v_tag_426_; 
lean_dec_ref(v_a_416_);
lean_dec_ref(v_preDefs_415_);
lean_dec_ref(v___x_414_);
lean_dec_ref(v_recArgInfos_413_);
v_tag_426_ = 0;
struct lean_results_1 _res = {v_bs_419_, v_tag_426_};
return _res;
}
else
{
lean_object* v___x_427_; lean_object* v_v_428_; lean_object* v___x_429_; lean_object* v_bs_x27_430_; lean_object* v_a_432_; lean_object* v___x_438_; 
v___x_427_ = l_Lean_instInhabitedExpr;
v_v_428_ = lean_array_uget(v_bs_419_, v_i_418_);
v___x_429_ = lean_unsigned_to_nat(0u);
v_bs_x27_430_ = lean_array_uset(v_bs_419_, v_i_418_, v___x_429_);
v___x_438_ = lean_usize_to_nat(v_i_418_);
if (v_a_410_ == 0)
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___y_442_; uint8_t v___y_443_; 
v___x_439_ = lean_array_get_borrowed(v___x_427_, v_a_411_, v___x_438_);
v___x_440_ = lean_array_get_borrowed(v___x_427_, v_a_412_, v___x_438_);
lean_dec(v___x_438_);
lean_inc(v___x_440_);
lean_inc(v___x_439_);
lean_inc_ref(v___x_414_);
lean_inc_ref(v_recArgInfos_413_);
v___x_441_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_mkBRecOnF___boxed), 10, 5);
lean_closure_set(v___x_441_, 0, v_recArgInfos_413_);
lean_closure_set(v___x_441_, 1, v___x_414_);
lean_closure_set(v___x_441_, 2, v_v_428_);
lean_closure_set(v___x_441_, 3, v___x_439_);
lean_closure_set(v___x_441_, 4, v___x_440_);
lean_inc_ref(v_preDefs_415_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(v_preDefs_415_, v___x_441_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
v_a_432_ = v___y_442_;
goto v___jp_431_;
}
else
{
uint8_t v_tag_444_; 
lean_dec_ref(v_bs_x27_430_);
lean_dec_ref(v_a_416_);
lean_dec_ref(v_preDefs_415_);
lean_dec_ref(v___x_414_);
lean_dec_ref(v_recArgInfos_413_);
v_tag_444_ = 1;
struct lean_results_1 _res = {v___y_442_, v_tag_444_};
return _res;
}
}
else
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___y_448_; lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_445_ = lean_array_get_borrowed(v___x_427_, v_a_411_, v___x_438_);
v___x_446_ = lean_array_get_borrowed(v___x_427_, v_a_412_, v___x_438_);
lean_dec(v___x_438_);
lean_inc_ref(v_a_416_);
v___x_463_ = lean_apply_1(v_a_416_, v___x_429_);
v___x_464_ = l_Lean_Expr_isApp(v___x_463_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; 
lean_dec_ref(v___x_463_);
v___x_465_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg___closed__0));
v___y_448_ = v___x_465_;
goto v___jp_447_;
}
else
{
lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_466_ = l_Lean_Expr_getAppNumArgs(v___x_463_);
v___x_467_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_466_, v___x_463_);
lean_dec_ref(v___x_463_);
lean_dec(v___x_466_);
v___y_448_ = v___x_467_;
goto v___jp_447_;
}
v___jp_447_:
{
lean_object* v___x_449_; lean_object* v___y_450_; uint8_t v___y_451_; 
lean_inc(v___x_446_);
lean_inc(v___x_445_);
lean_inc_ref(v___x_414_);
lean_inc_ref(v_recArgInfos_413_);
v___x_449_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_mkIndPredBRecOnF___boxed), 11, 6);
lean_closure_set(v___x_449_, 0, v_recArgInfos_413_);
lean_closure_set(v___x_449_, 1, v___x_414_);
lean_closure_set(v___x_449_, 2, v_v_428_);
lean_closure_set(v___x_449_, 3, v___x_445_);
lean_closure_set(v___x_449_, 4, v___x_446_);
lean_closure_set(v___x_449_, 5, v___y_448_);
lean_inc_ref(v_preDefs_415_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(v_preDefs_415_, v___x_449_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
lean_object* v_fst_452_; lean_object* v_snd_453_; lean_object* v___x_454_; uint8_t v___x_455_; 
v_fst_452_ = lean_ctor_get(v___y_450_, 0);
lean_inc(v_fst_452_);
v_snd_453_ = lean_ctor_get(v___y_450_, 1);
lean_inc(v_snd_453_);
lean_dec(v___y_450_);
v___x_454_ = lean_array_get_size(v_snd_453_);
v___x_455_ = lean_nat_dec_lt(v___x_429_, v___x_454_);
if (v___x_455_ == 0)
{
lean_dec(v_snd_453_);
v_a_432_ = v_fst_452_;
goto v___jp_431_;
}
else
{
lean_object* v___x_456_; size_t v___x_457_; size_t v___x_458_; lean_object* v___y_459_; uint8_t v___y_460_; 
v___x_456_ = lean_box(0);
v___x_457_ = ((size_t)0ULL);
v___x_458_ = lean_usize_of_nat(v___x_454_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__13(v_snd_453_, v___x_457_, v___x_458_, v___x_456_, v___y_420_, v___y_421_, v___y_422_, v___y_423_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
lean_dec(v_snd_453_);
if (v___y_460_ == 0)
{
lean_dec(v___y_459_);
v_a_432_ = v_fst_452_;
goto v___jp_431_;
}
else
{
uint8_t v_tag_461_; 
lean_dec(v_fst_452_);
lean_dec_ref(v_bs_x27_430_);
lean_dec_ref(v_a_416_);
lean_dec_ref(v_preDefs_415_);
lean_dec_ref(v___x_414_);
lean_dec_ref(v_recArgInfos_413_);
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_459_, v_tag_461_};
return _res;
}
}
}
else
{
uint8_t v_tag_462_; 
lean_dec_ref(v_bs_x27_430_);
lean_dec_ref(v_a_416_);
lean_dec_ref(v_preDefs_415_);
lean_dec_ref(v___x_414_);
lean_dec_ref(v_recArgInfos_413_);
v_tag_462_ = 1;
struct lean_results_1 _res = {v___y_450_, v_tag_462_};
return _res;
}
}
}
v___jp_431_:
{
size_t v___x_433_; size_t v___x_434_; lean_object* v___x_435_; 
v___x_433_ = ((size_t)1ULL);
v___x_434_ = lean_usize_add(v_i_418_, v___x_433_);
v___x_435_ = lean_array_uset(v_bs_x27_430_, v_i_418_, v_a_432_);
v_i_418_ = v___x_434_;
v_bs_419_ = v___x_435_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg___boxed(lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_recArgInfos_471_, lean_object* v___x_472_, lean_object* v_preDefs_473_, lean_object* v_a_474_, lean_object* v_sz_475_, lean_object* v_i_476_, lean_object* v_bs_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
uint8_t v_a_24506__boxed_483_; size_t v_sz_boxed_484_; size_t v_i_boxed_485_; lean_object* v_res_486_; 
v_a_24506__boxed_483_ = lean_unbox(v_a_468_);
v_sz_boxed_484_ = lean_unbox_usize(v_sz_475_);
lean_dec(v_sz_475_);
v_i_boxed_485_ = lean_unbox_usize(v_i_476_);
lean_dec(v_i_476_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg(v_a_24506__boxed_483_, v_a_469_, v_a_470_, v_recArgInfos_471_, v___x_472_, v_preDefs_473_, v_a_474_, v_sz_boxed_484_, v_i_boxed_485_, v_bs_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
v_res_486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_486_, 0, _res.v0);
}
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec_ref(v_a_470_);
lean_dec_ref(v_a_469_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11_spec__21(lean_object* v_msgData_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v___x_493_; lean_object* v_env_494_; uint8_t v___x_495_; lean_object* v_env_496_; lean_object* v___x_497_; lean_object* v_toCold_498_; lean_object* v_mctx_499_; lean_object* v_lctx_500_; lean_object* v_options_501_; lean_object* v___x_502_; lean_object* v___x_503_; uint8_t v_tag_504_; 
v___x_493_ = lean_st_ref_get(v___y_491_);
v_env_494_ = lean_ctor_get(v___x_493_, 0);
lean_inc_ref(v_env_494_);
lean_dec(v___x_493_);
v___x_495_ = 0;
v_env_496_ = l_Lean_Environment_setRecordingDeps(v_env_494_, v___x_495_);
v___x_497_ = lean_st_ref_get(v___y_489_);
v_toCold_498_ = lean_ctor_get(v___y_490_, 0);
v_mctx_499_ = lean_ctor_get(v___x_497_, 0);
lean_inc_ref(v_mctx_499_);
lean_dec(v___x_497_);
v_lctx_500_ = lean_ctor_get(v___y_488_, 2);
v_options_501_ = lean_ctor_get(v_toCold_498_, 2);
lean_inc_ref(v_options_501_);
lean_inc_ref(v_lctx_500_);
v___x_502_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_502_, 0, v_env_496_);
lean_ctor_set(v___x_502_, 1, v_mctx_499_);
lean_ctor_set(v___x_502_, 2, v_lctx_500_);
lean_ctor_set(v___x_502_, 3, v_options_501_);
v___x_503_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_502_);
lean_ctor_set(v___x_503_, 1, v_msgData_487_);
v_tag_504_ = 0;
struct lean_results_1 _res = {v___x_503_, v_tag_504_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11_spec__21___boxed(lean_object* v_msgData_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_){
_start:
{
lean_object* v_res_511_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11_spec__21(v_msgData_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_);
v_res_511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_511_, 0, _res.v0);
}
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
return v_res_511_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(lean_object* v_cls_515_, lean_object* v_msg_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_){
_start:
{
lean_object* v_ref_522_; lean_object* v___y_523_; uint8_t v___y_524_; lean_object* v___x_525_; lean_object* v_traceState_526_; lean_object* v_env_527_; lean_object* v_nextMacroScope_528_; lean_object* v_ngen_529_; lean_object* v_auxDeclNGen_530_; lean_object* v_cache_531_; lean_object* v_recordedDeps_532_; lean_object* v_messages_533_; lean_object* v_infoState_534_; lean_object* v_snapshotTasks_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_563_; 
v_ref_522_ = lean_ctor_get(v___y_519_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11_spec__21(v_msg_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_);
v___y_523_ = _res.v0;
v___y_524_ = _res.v1;
}
v___x_525_ = lean_st_ref_take(v___y_520_);
v_traceState_526_ = lean_ctor_get(v___x_525_, 4);
v_env_527_ = lean_ctor_get(v___x_525_, 0);
v_nextMacroScope_528_ = lean_ctor_get(v___x_525_, 1);
v_ngen_529_ = lean_ctor_get(v___x_525_, 2);
v_auxDeclNGen_530_ = lean_ctor_get(v___x_525_, 3);
v_cache_531_ = lean_ctor_get(v___x_525_, 5);
v_recordedDeps_532_ = lean_ctor_get(v___x_525_, 6);
v_messages_533_ = lean_ctor_get(v___x_525_, 7);
v_infoState_534_ = lean_ctor_get(v___x_525_, 8);
v_snapshotTasks_535_ = lean_ctor_get(v___x_525_, 9);
v_isSharedCheck_563_ = !lean_is_exclusive(v___x_525_);
if (v_isSharedCheck_563_ == 0)
{
v___x_537_ = v___x_525_;
v_isShared_538_ = v_isSharedCheck_563_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_snapshotTasks_535_);
lean_inc(v_infoState_534_);
lean_inc(v_messages_533_);
lean_inc(v_recordedDeps_532_);
lean_inc(v_cache_531_);
lean_inc(v_traceState_526_);
lean_inc(v_auxDeclNGen_530_);
lean_inc(v_ngen_529_);
lean_inc(v_nextMacroScope_528_);
lean_inc(v_env_527_);
lean_dec(v___x_525_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_563_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
uint64_t v_tid_539_; lean_object* v_traces_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_562_; 
v_tid_539_ = lean_ctor_get_uint64(v_traceState_526_, sizeof(void*)*1);
v_traces_540_ = lean_ctor_get(v_traceState_526_, 0);
v_isSharedCheck_562_ = !lean_is_exclusive(v_traceState_526_);
if (v_isSharedCheck_562_ == 0)
{
v___x_542_ = v_traceState_526_;
v_isShared_543_ = v_isSharedCheck_562_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_traces_540_);
lean_dec(v_traceState_526_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_562_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v___x_544_; lean_object* v___x_545_; double v___x_546_; uint8_t v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_555_; 
v___x_544_ = lean_box(0);
v___x_545_ = lean_box(0);
v___x_546_ = lean_float_of_bits(0ULL);
v___x_547_ = 0;
v___x_548_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___closed__0));
v___x_549_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_549_, 0, v_cls_515_);
lean_ctor_set(v___x_549_, 1, v___x_545_);
lean_ctor_set(v___x_549_, 2, v___x_548_);
lean_ctor_set_float(v___x_549_, sizeof(void*)*3, v___x_546_);
lean_ctor_set_float(v___x_549_, sizeof(void*)*3 + 8, v___x_546_);
lean_ctor_set_uint8(v___x_549_, sizeof(void*)*3 + 16, v___x_547_);
v___x_550_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___closed__1));
v___x_551_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_551_, 0, v___x_549_);
lean_ctor_set(v___x_551_, 1, v___y_523_);
lean_ctor_set(v___x_551_, 2, v___x_550_);
lean_inc(v_ref_522_);
v___x_552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_552_, 0, v_ref_522_);
lean_ctor_set(v___x_552_, 1, v___x_551_);
v___x_553_ = l_Lean_PersistentArray_push___redArg(v_traces_540_, v___x_552_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 0, v___x_553_);
v___x_555_ = v___x_542_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_553_);
lean_ctor_set_uint64(v_reuseFailAlloc_561_, sizeof(void*)*1, v_tid_539_);
v___x_555_ = v_reuseFailAlloc_561_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
lean_object* v___x_557_; 
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 4, v___x_555_);
v___x_557_ = v___x_537_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v_env_527_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_nextMacroScope_528_);
lean_ctor_set(v_reuseFailAlloc_560_, 2, v_ngen_529_);
lean_ctor_set(v_reuseFailAlloc_560_, 3, v_auxDeclNGen_530_);
lean_ctor_set(v_reuseFailAlloc_560_, 4, v___x_555_);
lean_ctor_set(v_reuseFailAlloc_560_, 5, v_cache_531_);
lean_ctor_set(v_reuseFailAlloc_560_, 6, v_recordedDeps_532_);
lean_ctor_set(v_reuseFailAlloc_560_, 7, v_messages_533_);
lean_ctor_set(v_reuseFailAlloc_560_, 8, v_infoState_534_);
lean_ctor_set(v_reuseFailAlloc_560_, 9, v_snapshotTasks_535_);
v___x_557_ = v_reuseFailAlloc_560_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_558_; uint8_t v_tag_559_; 
v___x_558_ = lean_st_ref_put(v___y_520_, v___x_557_);
v_tag_559_ = 0;
struct lean_results_1 _res = {v___x_544_, v_tag_559_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11___boxed(lean_object* v_cls_564_, lean_object* v_msg_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_){
_start:
{
lean_object* v_res_571_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v_cls_564_, v_msg_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
v_res_571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_571_, 0, _res.v0);
}
lean_dec(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec(v___y_567_);
lean_dec_ref(v___y_566_);
return v_res_571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___redArg(lean_object* v_declName_572_, uint8_t v_s_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
lean_object* v___x_577_; lean_object* v_env_578_; lean_object* v_nextMacroScope_579_; lean_object* v_ngen_580_; lean_object* v_auxDeclNGen_581_; lean_object* v_traceState_582_; lean_object* v_recordedDeps_583_; lean_object* v_messages_584_; lean_object* v_infoState_585_; lean_object* v_snapshotTasks_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_615_; 
v___x_577_ = lean_st_ref_take(v___y_575_);
v_env_578_ = lean_ctor_get(v___x_577_, 0);
v_nextMacroScope_579_ = lean_ctor_get(v___x_577_, 1);
v_ngen_580_ = lean_ctor_get(v___x_577_, 2);
v_auxDeclNGen_581_ = lean_ctor_get(v___x_577_, 3);
v_traceState_582_ = lean_ctor_get(v___x_577_, 4);
v_recordedDeps_583_ = lean_ctor_get(v___x_577_, 6);
v_messages_584_ = lean_ctor_get(v___x_577_, 7);
v_infoState_585_ = lean_ctor_get(v___x_577_, 8);
v_snapshotTasks_586_ = lean_ctor_get(v___x_577_, 9);
v_isSharedCheck_615_ = !lean_is_exclusive(v___x_577_);
if (v_isSharedCheck_615_ == 0)
{
lean_object* v_unused_616_; 
v_unused_616_ = lean_ctor_get(v___x_577_, 5);
lean_dec(v_unused_616_);
v___x_588_ = v___x_577_;
v_isShared_589_ = v_isSharedCheck_615_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_snapshotTasks_586_);
lean_inc(v_infoState_585_);
lean_inc(v_messages_584_);
lean_inc(v_recordedDeps_583_);
lean_inc(v_traceState_582_);
lean_inc(v_auxDeclNGen_581_);
lean_inc(v_ngen_580_);
lean_inc(v_nextMacroScope_579_);
lean_inc(v_env_578_);
lean_dec(v___x_577_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_615_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
uint8_t v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_595_; 
v___x_590_ = 0;
v___x_591_ = lean_box(0);
v___x_592_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_578_, v_declName_572_, v_s_573_, v___x_590_, v___x_591_);
v___x_593_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1);
if (v_isShared_589_ == 0)
{
lean_ctor_set(v___x_588_, 5, v___x_593_);
lean_ctor_set(v___x_588_, 0, v___x_592_);
v___x_595_ = v___x_588_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_614_; 
v_reuseFailAlloc_614_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_614_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_614_, 1, v_nextMacroScope_579_);
lean_ctor_set(v_reuseFailAlloc_614_, 2, v_ngen_580_);
lean_ctor_set(v_reuseFailAlloc_614_, 3, v_auxDeclNGen_581_);
lean_ctor_set(v_reuseFailAlloc_614_, 4, v_traceState_582_);
lean_ctor_set(v_reuseFailAlloc_614_, 5, v___x_593_);
lean_ctor_set(v_reuseFailAlloc_614_, 6, v_recordedDeps_583_);
lean_ctor_set(v_reuseFailAlloc_614_, 7, v_messages_584_);
lean_ctor_set(v_reuseFailAlloc_614_, 8, v_infoState_585_);
lean_ctor_set(v_reuseFailAlloc_614_, 9, v_snapshotTasks_586_);
v___x_595_ = v_reuseFailAlloc_614_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v_mctx_598_; lean_object* v_zetaDeltaFVarIds_599_; lean_object* v_postponed_600_; lean_object* v_diag_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_612_; 
v___x_596_ = lean_st_ref_put(v___y_575_, v___x_595_);
v___x_597_ = lean_st_ref_take(v___y_574_);
v_mctx_598_ = lean_ctor_get(v___x_597_, 0);
v_zetaDeltaFVarIds_599_ = lean_ctor_get(v___x_597_, 2);
v_postponed_600_ = lean_ctor_get(v___x_597_, 3);
v_diag_601_ = lean_ctor_get(v___x_597_, 4);
v_isSharedCheck_612_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_612_ == 0)
{
lean_object* v_unused_613_; 
v_unused_613_ = lean_ctor_get(v___x_597_, 1);
lean_dec(v_unused_613_);
v___x_603_ = v___x_597_;
v_isShared_604_ = v_isSharedCheck_612_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_diag_601_);
lean_inc(v_postponed_600_);
lean_inc(v_zetaDeltaFVarIds_599_);
lean_inc(v_mctx_598_);
lean_dec(v___x_597_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_612_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_608_; 
v___x_605_ = lean_box(0);
v___x_606_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 1, v___x_606_);
v___x_608_ = v___x_603_;
goto v_reusejp_607_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v_mctx_598_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v___x_606_);
lean_ctor_set(v_reuseFailAlloc_611_, 2, v_zetaDeltaFVarIds_599_);
lean_ctor_set(v_reuseFailAlloc_611_, 3, v_postponed_600_);
lean_ctor_set(v_reuseFailAlloc_611_, 4, v_diag_601_);
v___x_608_ = v_reuseFailAlloc_611_;
goto v_reusejp_607_;
}
v_reusejp_607_:
{
lean_object* v___x_609_; uint8_t v_tag_610_; 
v___x_609_ = lean_st_ref_put(v___y_574_, v___x_608_);
v_tag_610_ = 0;
struct lean_results_1 _res = {v___x_605_, v_tag_610_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___redArg___boxed(lean_object* v_declName_617_, lean_object* v_s_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
uint8_t v_s_boxed_622_; lean_object* v_res_623_; 
v_s_boxed_622_ = lean_unbox(v_s_618_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___redArg(v_declName_617_, v_s_boxed_622_, v___y_619_, v___y_620_);
v_res_623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_623_, 0, _res.v0);
}
lean_dec(v___y_620_);
lean_dec(v___y_619_);
return v_res_623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19(lean_object* v_declName_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
uint8_t v___x_630_; 
v___x_630_ = 0;
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___redArg(v_declName_624_, v___x_630_, v___y_626_, v___y_628_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19___boxed(lean_object* v_declName_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_){
_start:
{
lean_object* v_res_639_; 
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19(v_declName_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
v_res_639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_639_, 0, _res.v0);
}
lean_dec(v___y_637_);
lean_dec_ref(v___y_636_);
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
return v_res_639_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16(size_t v_sz_640_, size_t v_i_641_, lean_object* v_bs_642_){
_start:
{
uint8_t v___x_643_; 
v___x_643_ = lean_usize_dec_lt(v_i_641_, v_sz_640_);
if (v___x_643_ == 0)
{
return v_bs_642_;
}
else
{
lean_object* v_v_644_; lean_object* v_declName_645_; lean_object* v___x_646_; lean_object* v_bs_x27_647_; size_t v___x_648_; size_t v___x_649_; lean_object* v___x_650_; 
v_v_644_ = lean_array_uget_borrowed(v_bs_642_, v_i_641_);
v_declName_645_ = lean_ctor_get(v_v_644_, 3);
lean_inc(v_declName_645_);
v___x_646_ = lean_unsigned_to_nat(0u);
v_bs_x27_647_ = lean_array_uset(v_bs_642_, v_i_641_, v___x_646_);
v___x_648_ = ((size_t)1ULL);
v___x_649_ = lean_usize_add(v_i_641_, v___x_648_);
v___x_650_ = lean_array_uset(v_bs_x27_647_, v_i_641_, v_declName_645_);
v_i_641_ = v___x_649_;
v_bs_642_ = v___x_650_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16___boxed(lean_object* v_sz_652_, lean_object* v_i_653_, lean_object* v_bs_654_){
_start:
{
size_t v_sz_boxed_655_; size_t v_i_boxed_656_; lean_object* v_res_657_; 
v_sz_boxed_655_ = lean_unbox_usize(v_sz_652_);
lean_dec(v_sz_652_);
v_i_boxed_656_ = lean_unbox_usize(v_i_653_);
lean_dec(v_i_653_);
v_res_657_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16(v_sz_boxed_655_, v_i_boxed_656_, v_bs_654_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg(lean_object* v_preDefs_661_, lean_object* v_xs_662_, uint8_t v_a_663_, lean_object* v___x_664_, size_t v_sz_665_, size_t v_i_666_, lean_object* v_bs_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
uint8_t v___x_673_; 
v___x_673_ = lean_usize_dec_lt(v_i_666_, v_sz_665_);
if (v___x_673_ == 0)
{
uint8_t v_tag_674_; 
lean_dec(v___x_664_);
lean_dec_ref(v_preDefs_661_);
v_tag_674_ = 0;
struct lean_results_1 _res = {v_bs_667_, v_tag_674_};
return _res;
}
else
{
lean_object* v___x_675_; lean_object* v_v_676_; lean_object* v___x_677_; lean_object* v_bs_x27_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v_levelParams_681_; lean_object* v_modifiers_682_; lean_object* v_declName_683_; lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v___x_686_; lean_object* v___y_687_; uint8_t v___y_688_; 
v___x_675_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v_v_676_ = lean_array_uget(v_bs_667_, v_i_666_);
v___x_677_ = lean_unsigned_to_nat(0u);
v_bs_x27_678_ = lean_array_uset(v_bs_667_, v_i_666_, v___x_677_);
v___x_679_ = lean_usize_to_nat(v_i_666_);
v___x_680_ = lean_array_get_borrowed(v___x_675_, v_preDefs_661_, v___x_679_);
lean_dec(v___x_679_);
v_levelParams_681_ = lean_ctor_get(v___x_680_, 1);
v_modifiers_682_ = lean_ctor_get(v___x_680_, 2);
v_declName_683_ = lean_ctor_get(v___x_680_, 3);
v___x_684_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___closed__1));
lean_inc(v_declName_683_);
v___x_685_ = l_Lean_Name_append(v_declName_683_, v___x_684_);
v___x_686_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_662_, v_v_676_, v_a_663_, v___x_673_, v_a_663_, v___x_673_, v___x_686_, v___y_668_, v___y_669_, v___y_670_, v___y_671_);
v___y_687_ = _res.v0;
v___y_688_ = _res.v1;
}
if (v___y_688_ == 0)
{
lean_object* v___y_689_; uint8_t v___y_690_; 
{
struct lean_results_1 _res = l_Lean_Elab_eraseRecAppSyntaxExpr(v___y_687_, v___y_670_, v___y_671_);
v___y_689_ = _res.v0;
v___y_690_ = _res.v1;
}
if (v___y_690_ == 0)
{
size_t v_sz_691_; size_t v___x_692_; lean_object* v___x_693_; lean_object* v___y_694_; uint8_t v___y_695_; 
v_sz_691_ = lean_array_size(v_preDefs_661_);
v___x_692_ = ((size_t)0ULL);
lean_inc_ref(v_preDefs_661_);
v___x_693_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16(v_sz_691_, v___x_692_, v_preDefs_661_);
lean_inc(v___y_689_);
{
struct lean_results_1 _res = l_Lean_Elab_ensureNoRecFn(v___x_693_, v___y_689_, v___y_668_, v___y_669_, v___y_670_, v___y_671_);
v___y_694_ = _res.v0;
v___y_695_ = _res.v1;
}
if (v___y_695_ == 0)
{
lean_object* v___x_696_; 
lean_dec(v___y_694_);
lean_inc(v___y_689_);
v___x_696_ = lean_infer_type(v___y_689_, v___y_668_, v___y_669_, v___y_670_, v___y_671_);
if (lean_ptr_tag(v___x_696_) == 0)
{
lean_object* v_a_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_769_; 
v_a_697_ = lean_ctor_get(v___x_696_, 0);
v_isSharedCheck_769_ = !lean_is_exclusive(v___x_696_);
if (v_isSharedCheck_769_ == 0)
{
v___x_699_ = v___x_696_;
v_isShared_700_ = v_isSharedCheck_769_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_a_697_);
lean_dec(v___x_696_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_769_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___y_701_; uint8_t v___y_702_; 
{
struct lean_results_1 _res = l_Lean_Meta_letToHave(v_a_697_, v___y_668_, v___y_669_, v___y_670_, v___y_671_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
if (v___y_702_ == 0)
{
lean_object* v___x_703_; lean_object* v_env_704_; uint8_t v_isUnsafe_705_; uint32_t v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; uint8_t v___y_710_; 
v___x_703_ = lean_st_ref_get(v___y_671_);
v_env_704_ = lean_ctor_get(v___x_703_, 0);
lean_inc_ref(v_env_704_);
lean_dec(v___x_703_);
v_isUnsafe_705_ = lean_ctor_get_uint8(v_modifiers_682_, sizeof(void*)*3 + 4);
lean_inc(v___y_689_);
v___x_706_ = l_Lean_getMaxHeight(v_env_704_, v___y_689_);
lean_inc(v_levelParams_681_);
lean_inc(v___x_685_);
v___x_707_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_707_, 0, v___x_685_);
lean_ctor_set(v___x_707_, 1, v_levelParams_681_);
lean_ctor_set(v___x_707_, 2, v___y_701_);
v___x_708_ = lean_box(1);
if (v_isUnsafe_705_ == 0)
{
uint8_t v___x_766_; 
v___x_766_ = 1;
v___y_710_ = v___x_766_;
goto v___jp_709_;
}
else
{
uint8_t v___x_767_; 
v___x_767_ = 0;
v___y_710_ = v___x_767_;
goto v___jp_709_;
}
v___jp_709_:
{
lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_715_; 
v___x_711_ = lean_box(0);
lean_inc(v___x_685_);
v___x_712_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_712_, 0, v___x_685_);
lean_ctor_set(v___x_712_, 1, v___x_711_);
v___x_713_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_713_, 0, v___x_707_);
lean_ctor_set(v___x_713_, 1, v___y_689_);
lean_ctor_set(v___x_713_, 2, v___x_708_);
lean_ctor_set(v___x_713_, 3, v___x_712_);
lean_ctor_set_uint8(v___x_713_, sizeof(void*)*4, v___y_710_);
if (v_isShared_700_ == 0)
{
lean_ctor_set_tag(v___x_699_, 1);
lean_ctor_set(v___x_699_, 0, v___x_713_);
v___x_715_ = v___x_699_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_713_);
v___x_715_ = v_reuseFailAlloc_765_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
lean_object* v___y_716_; uint8_t v___y_717_; 
{
struct lean_results_1 _res = l_Lean_addDecl(v___x_715_, v_a_663_, v___y_670_, v___y_671_);
v___y_716_ = _res.v0;
v___y_717_ = _res.v1;
}
if (v___y_717_ == 0)
{
lean_object* v___x_718_; lean_object* v_env_719_; lean_object* v_nextMacroScope_720_; lean_object* v_ngen_721_; lean_object* v_auxDeclNGen_722_; lean_object* v_traceState_723_; lean_object* v_recordedDeps_724_; lean_object* v_messages_725_; lean_object* v_infoState_726_; lean_object* v_snapshotTasks_727_; lean_object* v___x_729_; uint8_t v_isShared_730_; uint8_t v_isSharedCheck_762_; 
lean_dec(v___y_716_);
v___x_718_ = lean_st_ref_take(v___y_671_);
v_env_719_ = lean_ctor_get(v___x_718_, 0);
v_nextMacroScope_720_ = lean_ctor_get(v___x_718_, 1);
v_ngen_721_ = lean_ctor_get(v___x_718_, 2);
v_auxDeclNGen_722_ = lean_ctor_get(v___x_718_, 3);
v_traceState_723_ = lean_ctor_get(v___x_718_, 4);
v_recordedDeps_724_ = lean_ctor_get(v___x_718_, 6);
v_messages_725_ = lean_ctor_get(v___x_718_, 7);
v_infoState_726_ = lean_ctor_get(v___x_718_, 8);
v_snapshotTasks_727_ = lean_ctor_get(v___x_718_, 9);
v_isSharedCheck_762_ = !lean_is_exclusive(v___x_718_);
if (v_isSharedCheck_762_ == 0)
{
lean_object* v_unused_763_; 
v_unused_763_ = lean_ctor_get(v___x_718_, 5);
lean_dec(v_unused_763_);
v___x_729_ = v___x_718_;
v_isShared_730_ = v_isSharedCheck_762_;
goto v_resetjp_728_;
}
else
{
lean_inc(v_snapshotTasks_727_);
lean_inc(v_infoState_726_);
lean_inc(v_messages_725_);
lean_inc(v_recordedDeps_724_);
lean_inc(v_traceState_723_);
lean_inc(v_auxDeclNGen_722_);
lean_inc(v_ngen_721_);
lean_inc(v_nextMacroScope_720_);
lean_inc(v_env_719_);
lean_dec(v___x_718_);
v___x_729_ = lean_box(0);
v_isShared_730_ = v_isSharedCheck_762_;
goto v_resetjp_728_;
}
v_resetjp_728_:
{
lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_734_; 
lean_inc(v___x_685_);
v___x_731_ = l_Lean_setDefHeightOverride(v_env_719_, v___x_685_, v___x_706_);
v___x_732_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__1);
if (v_isShared_730_ == 0)
{
lean_ctor_set(v___x_729_, 5, v___x_732_);
lean_ctor_set(v___x_729_, 0, v___x_731_);
v___x_734_ = v___x_729_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_731_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v_nextMacroScope_720_);
lean_ctor_set(v_reuseFailAlloc_761_, 2, v_ngen_721_);
lean_ctor_set(v_reuseFailAlloc_761_, 3, v_auxDeclNGen_722_);
lean_ctor_set(v_reuseFailAlloc_761_, 4, v_traceState_723_);
lean_ctor_set(v_reuseFailAlloc_761_, 5, v___x_732_);
lean_ctor_set(v_reuseFailAlloc_761_, 6, v_recordedDeps_724_);
lean_ctor_set(v_reuseFailAlloc_761_, 7, v_messages_725_);
lean_ctor_set(v_reuseFailAlloc_761_, 8, v_infoState_726_);
lean_ctor_set(v_reuseFailAlloc_761_, 9, v_snapshotTasks_727_);
v___x_734_ = v_reuseFailAlloc_761_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v_mctx_737_; lean_object* v_zetaDeltaFVarIds_738_; lean_object* v_postponed_739_; lean_object* v_diag_740_; lean_object* v___x_742_; uint8_t v_isShared_743_; uint8_t v_isSharedCheck_759_; 
v___x_735_ = lean_st_ref_put(v___y_671_, v___x_734_);
v___x_736_ = lean_st_ref_take(v___y_669_);
v_mctx_737_ = lean_ctor_get(v___x_736_, 0);
v_zetaDeltaFVarIds_738_ = lean_ctor_get(v___x_736_, 2);
v_postponed_739_ = lean_ctor_get(v___x_736_, 3);
v_diag_740_ = lean_ctor_get(v___x_736_, 4);
v_isSharedCheck_759_ = !lean_is_exclusive(v___x_736_);
if (v_isSharedCheck_759_ == 0)
{
lean_object* v_unused_760_; 
v_unused_760_ = lean_ctor_get(v___x_736_, 1);
lean_dec(v_unused_760_);
v___x_742_ = v___x_736_;
v_isShared_743_ = v_isSharedCheck_759_;
goto v_resetjp_741_;
}
else
{
lean_inc(v_diag_740_);
lean_inc(v_postponed_739_);
lean_inc(v_zetaDeltaFVarIds_738_);
lean_inc(v_mctx_737_);
lean_dec(v___x_736_);
v___x_742_ = lean_box(0);
v_isShared_743_ = v_isSharedCheck_759_;
goto v_resetjp_741_;
}
v_resetjp_741_:
{
lean_object* v___x_744_; lean_object* v___x_746_; 
v___x_744_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__6);
if (v_isShared_743_ == 0)
{
lean_ctor_set(v___x_742_, 1, v___x_744_);
v___x_746_ = v___x_742_;
goto v_reusejp_745_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_mctx_737_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v___x_744_);
lean_ctor_set(v_reuseFailAlloc_758_, 2, v_zetaDeltaFVarIds_738_);
lean_ctor_set(v_reuseFailAlloc_758_, 3, v_postponed_739_);
lean_ctor_set(v_reuseFailAlloc_758_, 4, v_diag_740_);
v___x_746_ = v_reuseFailAlloc_758_;
goto v_reusejp_745_;
}
v_reusejp_745_:
{
lean_object* v___x_747_; lean_object* v___y_748_; uint8_t v___y_749_; 
v___x_747_ = lean_st_ref_put(v___y_669_, v___x_746_);
lean_inc(v___x_685_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19(v___x_685_, v___y_668_, v___y_669_, v___y_670_, v___y_671_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
if (v___y_749_ == 0)
{
lean_object* v___x_750_; lean_object* v___x_751_; size_t v___x_752_; size_t v___x_753_; lean_object* v___x_754_; 
lean_dec(v___y_748_);
lean_inc(v___x_664_);
v___x_750_ = l_Lean_mkConst(v___x_685_, v___x_664_);
v___x_751_ = l_Lean_mkAppN(v___x_750_, v_xs_662_);
v___x_752_ = ((size_t)1ULL);
v___x_753_ = lean_usize_add(v_i_666_, v___x_752_);
v___x_754_ = lean_array_uset(v_bs_x27_678_, v_i_666_, v___x_751_);
v_i_666_ = v___x_753_;
v_bs_667_ = v___x_754_;
goto _start;
}
else
{
uint8_t v_tag_757_; 
lean_dec(v___x_685_);
lean_dec_ref(v_bs_x27_678_);
lean_dec(v___x_664_);
lean_dec_ref(v_preDefs_661_);
v_tag_757_ = 1;
struct lean_results_1 _res = {v___y_748_, v_tag_757_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_764_; 
lean_dec(v___x_685_);
lean_dec_ref(v_bs_x27_678_);
lean_dec(v___x_664_);
lean_dec_ref(v_preDefs_661_);
v_tag_764_ = 1;
struct lean_results_1 _res = {v___y_716_, v_tag_764_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_768_; 
lean_del_object(v___x_699_);
lean_dec(v___y_689_);
lean_dec(v___x_685_);
lean_dec_ref(v_bs_x27_678_);
lean_dec(v___x_664_);
lean_dec_ref(v_preDefs_661_);
v_tag_768_ = 1;
struct lean_results_1 _res = {v___y_701_, v_tag_768_};
return _res;
}
}
}
else
{
lean_object* v_a_770_; uint8_t v_tag_771_; 
lean_dec(v___y_689_);
lean_dec(v___x_685_);
lean_dec_ref(v_bs_x27_678_);
lean_dec(v___x_664_);
lean_dec_ref(v_preDefs_661_);
v_a_770_ = lean_ctor_get(v___x_696_, 0);
lean_inc(v_a_770_);
lean_dec_ref_known(v___x_696_, 1);
v_tag_771_ = 1;
struct lean_results_1 _res = {v_a_770_, v_tag_771_};
return _res;
}
}
else
{
uint8_t v_tag_772_; 
lean_dec(v___y_689_);
lean_dec(v___x_685_);
lean_dec_ref(v_bs_x27_678_);
lean_dec(v___x_664_);
lean_dec_ref(v_preDefs_661_);
v_tag_772_ = 1;
struct lean_results_1 _res = {v___y_694_, v_tag_772_};
return _res;
}
}
else
{
uint8_t v_tag_773_; 
lean_dec(v___x_685_);
lean_dec_ref(v_bs_x27_678_);
lean_dec(v___x_664_);
lean_dec_ref(v_preDefs_661_);
v_tag_773_ = 1;
struct lean_results_1 _res = {v___y_689_, v_tag_773_};
return _res;
}
}
else
{
uint8_t v_tag_774_; 
lean_dec(v___x_685_);
lean_dec_ref(v_bs_x27_678_);
lean_dec(v___x_664_);
lean_dec_ref(v_preDefs_661_);
v_tag_774_ = 1;
struct lean_results_1 _res = {v___y_687_, v_tag_774_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg___boxed(lean_object* v_preDefs_775_, lean_object* v_xs_776_, lean_object* v_a_777_, lean_object* v___x_778_, lean_object* v_sz_779_, lean_object* v_i_780_, lean_object* v_bs_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
uint8_t v_a_24924__boxed_787_; size_t v_sz_boxed_788_; size_t v_i_boxed_789_; lean_object* v_res_790_; 
v_a_24924__boxed_787_ = lean_unbox(v_a_777_);
v_sz_boxed_788_ = lean_unbox_usize(v_sz_779_);
lean_dec(v_sz_779_);
v_i_boxed_789_ = lean_unbox_usize(v_i_780_);
lean_dec(v_i_780_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg(v_preDefs_775_, v_xs_776_, v_a_24924__boxed_787_, v___x_778_, v_sz_boxed_788_, v_i_boxed_789_, v_bs_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
v_res_790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_790_, 0, _res.v0);
}
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec_ref(v_xs_776_);
return v_res_790_;
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__9(lean_object* v_as_791_, lean_object* v_bs_792_, lean_object* v_i_793_, lean_object* v_cs_794_){
_start:
{
lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_795_ = lean_array_get_size(v_as_791_);
v___x_796_ = lean_nat_dec_lt(v_i_793_, v___x_795_);
if (v___x_796_ == 0)
{
lean_dec(v_i_793_);
return v_cs_794_;
}
else
{
lean_object* v___x_797_; uint8_t v___x_798_; 
v___x_797_ = lean_array_get_size(v_bs_792_);
v___x_798_ = lean_nat_dec_lt(v_i_793_, v___x_797_);
if (v___x_798_ == 0)
{
lean_dec(v_i_793_);
return v_cs_794_;
}
else
{
lean_object* v_a_799_; lean_object* v_ref_800_; uint8_t v_kind_801_; lean_object* v_levelParams_802_; lean_object* v_modifiers_803_; lean_object* v_declName_804_; lean_object* v_binders_805_; lean_object* v_numSectionVars_806_; lean_object* v_type_807_; lean_object* v_termination_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_820_; 
v_a_799_ = lean_array_fget(v_as_791_, v_i_793_);
v_ref_800_ = lean_ctor_get(v_a_799_, 0);
v_kind_801_ = lean_ctor_get_uint8(v_a_799_, sizeof(void*)*9);
v_levelParams_802_ = lean_ctor_get(v_a_799_, 1);
v_modifiers_803_ = lean_ctor_get(v_a_799_, 2);
v_declName_804_ = lean_ctor_get(v_a_799_, 3);
v_binders_805_ = lean_ctor_get(v_a_799_, 4);
v_numSectionVars_806_ = lean_ctor_get(v_a_799_, 5);
v_type_807_ = lean_ctor_get(v_a_799_, 6);
v_termination_808_ = lean_ctor_get(v_a_799_, 8);
v_isSharedCheck_820_ = !lean_is_exclusive(v_a_799_);
if (v_isSharedCheck_820_ == 0)
{
lean_object* v_unused_821_; 
v_unused_821_ = lean_ctor_get(v_a_799_, 7);
lean_dec(v_unused_821_);
v___x_810_ = v_a_799_;
v_isShared_811_ = v_isSharedCheck_820_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_termination_808_);
lean_inc(v_type_807_);
lean_inc(v_numSectionVars_806_);
lean_inc(v_binders_805_);
lean_inc(v_declName_804_);
lean_inc(v_modifiers_803_);
lean_inc(v_levelParams_802_);
lean_inc(v_ref_800_);
lean_dec(v_a_799_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_820_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
lean_object* v_b_812_; lean_object* v___x_814_; 
v_b_812_ = lean_array_fget_borrowed(v_bs_792_, v_i_793_);
lean_inc(v_b_812_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 7, v_b_812_);
v___x_814_ = v___x_810_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v_ref_800_);
lean_ctor_set(v_reuseFailAlloc_819_, 1, v_levelParams_802_);
lean_ctor_set(v_reuseFailAlloc_819_, 2, v_modifiers_803_);
lean_ctor_set(v_reuseFailAlloc_819_, 3, v_declName_804_);
lean_ctor_set(v_reuseFailAlloc_819_, 4, v_binders_805_);
lean_ctor_set(v_reuseFailAlloc_819_, 5, v_numSectionVars_806_);
lean_ctor_set(v_reuseFailAlloc_819_, 6, v_type_807_);
lean_ctor_set(v_reuseFailAlloc_819_, 7, v_b_812_);
lean_ctor_set(v_reuseFailAlloc_819_, 8, v_termination_808_);
lean_ctor_set_uint8(v_reuseFailAlloc_819_, sizeof(void*)*9, v_kind_801_);
v___x_814_ = v_reuseFailAlloc_819_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_815_ = lean_unsigned_to_nat(1u);
v___x_816_ = lean_nat_add(v_i_793_, v___x_815_);
lean_dec(v_i_793_);
v___x_817_ = lean_array_push(v_cs_794_, v___x_814_);
v_i_793_ = v___x_816_;
v_cs_794_ = v___x_817_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__9___boxed(lean_object* v_as_822_, lean_object* v_bs_823_, lean_object* v_i_824_, lean_object* v_cs_825_){
_start:
{
lean_object* v_res_826_; 
v_res_826_ = l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__9(v_as_822_, v_bs_823_, v_i_824_, v_cs_825_);
lean_dec_ref(v_bs_823_);
lean_dec_ref(v_as_822_);
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___lam__0(lean_object* v_fixedParamPerms_827_, lean_object* v___x_828_, lean_object* v___x_829_, lean_object* v_xs_830_, lean_object* v_snd_831_, uint8_t v___x_832_, lean_object* v_ys_833_, lean_object* v_x_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
lean_object* v_perms_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; uint8_t v___x_844_; uint8_t v___x_845_; lean_object* v___y_846_; uint8_t v___y_847_; 
v_perms_840_ = lean_ctor_get(v_fixedParamPerms_827_, 1);
v___x_841_ = lean_array_get_borrowed(v___x_828_, v_perms_840_, v___x_829_);
lean_inc_ref(v_ys_833_);
lean_inc(v___x_841_);
v___x_842_ = l_Lean_Elab_FixedParamPerm_buildArgs___redArg(v___x_841_, v_xs_830_, v_ys_833_);
v___x_843_ = l_Lean_Expr_beta(v_snd_831_, v_ys_833_);
v___x_844_ = 0;
v___x_845_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_842_, v___x_843_, v___x_844_, v___x_832_, v___x_844_, v___x_832_, v___x_845_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
v___y_846_ = _res.v0;
v___y_847_ = _res.v1;
}
lean_dec_ref(v___x_842_);
struct lean_results_1 _res = {v___y_846_, v___y_847_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___lam__0___boxed(lean_object* v_fixedParamPerms_848_, lean_object* v___x_849_, lean_object* v___x_850_, lean_object* v_xs_851_, lean_object* v_snd_852_, lean_object* v___x_853_, lean_object* v_ys_854_, lean_object* v_x_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
uint8_t v___x_25147__boxed_861_; lean_object* v_res_862_; 
v___x_25147__boxed_861_ = lean_unbox(v___x_853_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___lam__0(v_fixedParamPerms_848_, v___x_849_, v___x_850_, v_xs_851_, v_snd_852_, v___x_25147__boxed_861_, v_ys_854_, v_x_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_);
v_res_862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_862_, 0, _res.v0);
}
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec_ref(v_x_855_);
lean_dec_ref(v_xs_851_);
lean_dec(v___x_850_);
lean_dec_ref(v___x_849_);
lean_dec_ref(v_fixedParamPerms_848_);
return v_res_862_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_863_; 
v___x_863_ = l_Array_instInhabited___redArg();
return v___x_863_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg(lean_object* v_fixedParamPerms_864_, lean_object* v_xs_865_, size_t v_sz_866_, size_t v_i_867_, lean_object* v_bs_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
uint8_t v___x_874_; 
v___x_874_ = lean_usize_dec_lt(v_i_867_, v_sz_866_);
if (v___x_874_ == 0)
{
uint8_t v_tag_875_; 
lean_dec_ref(v_xs_865_);
lean_dec_ref(v_fixedParamPerms_864_);
v_tag_875_ = 0;
struct lean_results_1 _res = {v_bs_868_, v_tag_875_};
return _res;
}
else
{
lean_object* v_v_876_; lean_object* v_fst_877_; lean_object* v_snd_878_; lean_object* v___x_879_; lean_object* v_bs_x27_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___f_884_; uint8_t v___x_885_; lean_object* v___y_886_; uint8_t v___y_887_; 
v_v_876_ = lean_array_uget_borrowed(v_bs_868_, v_i_867_);
v_fst_877_ = lean_ctor_get(v_v_876_, 0);
lean_inc(v_fst_877_);
v_snd_878_ = lean_ctor_get(v_v_876_, 1);
lean_inc(v_snd_878_);
v___x_879_ = lean_unsigned_to_nat(0u);
v_bs_x27_880_ = lean_array_uset(v_bs_868_, v_i_867_, v___x_879_);
v___x_881_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0);
v___x_882_ = lean_usize_to_nat(v_i_867_);
v___x_883_ = lean_box(v___x_874_);
lean_inc_ref(v_xs_865_);
lean_inc_ref(v_fixedParamPerms_864_);
v___f_884_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___lam__0___boxed), 13, 6);
lean_closure_set(v___f_884_, 0, v_fixedParamPerms_864_);
lean_closure_set(v___f_884_, 1, v___x_881_);
lean_closure_set(v___f_884_, 2, v___x_882_);
lean_closure_set(v___f_884_, 3, v_xs_865_);
lean_closure_set(v___f_884_, 4, v_snd_878_);
lean_closure_set(v___f_884_, 5, v___x_883_);
v___x_885_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg(v_fst_877_, v___f_884_, v___x_885_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
v___y_886_ = _res.v0;
v___y_887_ = _res.v1;
}
if (v___y_887_ == 0)
{
size_t v___x_888_; size_t v___x_889_; lean_object* v___x_890_; 
v___x_888_ = ((size_t)1ULL);
v___x_889_ = lean_usize_add(v_i_867_, v___x_888_);
v___x_890_ = lean_array_uset(v_bs_x27_880_, v_i_867_, v___y_886_);
v_i_867_ = v___x_889_;
v_bs_868_ = v___x_890_;
goto _start;
}
else
{
uint8_t v_tag_893_; 
lean_dec_ref(v_bs_x27_880_);
lean_dec_ref(v_xs_865_);
lean_dec_ref(v_fixedParamPerms_864_);
v_tag_893_ = 1;
struct lean_results_1 _res = {v___y_886_, v_tag_893_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___boxed(lean_object* v_fixedParamPerms_894_, lean_object* v_xs_895_, lean_object* v_sz_896_, lean_object* v_i_897_, lean_object* v_bs_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_){
_start:
{
size_t v_sz_boxed_904_; size_t v_i_boxed_905_; lean_object* v_res_906_; 
v_sz_boxed_904_ = lean_unbox_usize(v_sz_896_);
lean_dec(v_sz_896_);
v_i_boxed_905_ = lean_unbox_usize(v_i_897_);
lean_dec(v_i_897_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg(v_fixedParamPerms_894_, v_xs_895_, v_sz_boxed_904_, v_i_boxed_905_, v_bs_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
v_res_906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_906_, 0, _res.v0);
}
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
return v_res_906_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(lean_object* v_a_907_, lean_object* v_a_908_){
_start:
{
if (!lean_is_scalar(v_a_907_))
{
lean_object* v_head_910_; lean_object* v_tail_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_920_; 
v_head_910_ = lean_ctor_get(v_a_907_, 0);
v_tail_911_ = lean_ctor_get(v_a_907_, 1);
v_isSharedCheck_920_ = !lean_is_exclusive(v_a_907_);
if (v_isSharedCheck_920_ == 0)
{
v___x_913_ = v_a_907_;
v_isShared_914_ = v_isSharedCheck_920_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_tail_911_);
lean_inc(v_head_910_);
lean_dec(v_a_907_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_920_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
lean_object* v___x_915_; lean_object* v___x_917_; 
v___x_915_ = l_Lean_MessageData_ofExpr(v_head_910_);
if (v_isShared_914_ == 0)
{
lean_ctor_set(v___x_913_, 1, v_a_908_);
lean_ctor_set(v___x_913_, 0, v___x_915_);
v___x_917_ = v___x_913_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v___x_915_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v_a_908_);
v___x_917_ = v_reuseFailAlloc_919_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
v_a_907_ = v_tail_911_;
v_a_908_ = v___x_917_;
goto _start;
}
}
}
else
{
lean_object* v___x_909_; 
v___x_909_ = l_List_reverse___redArg(v_a_908_);
return v___x_909_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__15(lean_object* v_a_921_, lean_object* v_a_922_){
_start:
{
if (!lean_is_scalar(v_a_921_))
{
lean_object* v_head_924_; lean_object* v_tail_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_934_; 
v_head_924_ = lean_ctor_get(v_a_921_, 0);
v_tail_925_ = lean_ctor_get(v_a_921_, 1);
v_isSharedCheck_934_ = !lean_is_exclusive(v_a_921_);
if (v_isSharedCheck_934_ == 0)
{
v___x_927_ = v_a_921_;
v_isShared_928_ = v_isSharedCheck_934_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_tail_925_);
lean_inc(v_head_924_);
lean_dec(v_a_921_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_934_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_929_; lean_object* v___x_931_; 
v___x_929_ = l_Lean_mkLevelParam(v_head_924_);
if (v_isShared_928_ == 0)
{
lean_ctor_set(v___x_927_, 1, v_a_922_);
lean_ctor_set(v___x_927_, 0, v___x_929_);
v___x_931_ = v___x_927_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v___x_929_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_a_922_);
v___x_931_ = v_reuseFailAlloc_933_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
v_a_921_ = v_tail_925_;
v_a_922_ = v___x_931_;
goto _start;
}
}
}
else
{
lean_object* v___x_923_; 
v___x_923_ = l_List_reverse___redArg(v_a_922_);
return v___x_923_;
}
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__0(void){
_start:
{
lean_object* v___x_935_; 
v___x_935_ = l_instMonadEIO___redArg();
return v___x_935_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg(lean_object* v_msg_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v_toApplicative_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_1009_; 
v___x_946_ = lean_obj_once(&l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__0, &l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__0_once, _init_l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__0);
v___x_947_ = l_StateRefT_x27_instMonad___redArg(v___x_946_);
v_toApplicative_948_ = lean_ctor_get(v___x_947_, 0);
v_isSharedCheck_1009_ = !lean_is_exclusive(v___x_947_);
if (v_isSharedCheck_1009_ == 0)
{
lean_object* v_unused_1010_; 
v_unused_1010_ = lean_ctor_get(v___x_947_, 1);
lean_dec(v_unused_1010_);
v___x_950_ = v___x_947_;
v_isShared_951_ = v_isSharedCheck_1009_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_toApplicative_948_);
lean_dec(v___x_947_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_1009_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v_toFunctor_952_; lean_object* v_toSeq_953_; lean_object* v_toSeqLeft_954_; lean_object* v_toSeqRight_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_1007_; 
v_toFunctor_952_ = lean_ctor_get(v_toApplicative_948_, 0);
v_toSeq_953_ = lean_ctor_get(v_toApplicative_948_, 2);
v_toSeqLeft_954_ = lean_ctor_get(v_toApplicative_948_, 3);
v_toSeqRight_955_ = lean_ctor_get(v_toApplicative_948_, 4);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_toApplicative_948_);
if (v_isSharedCheck_1007_ == 0)
{
lean_object* v_unused_1008_; 
v_unused_1008_ = lean_ctor_get(v_toApplicative_948_, 1);
lean_dec(v_unused_1008_);
v___x_957_ = v_toApplicative_948_;
v_isShared_958_ = v_isSharedCheck_1007_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_toSeqRight_955_);
lean_inc(v_toSeqLeft_954_);
lean_inc(v_toSeq_953_);
lean_inc(v_toFunctor_952_);
lean_dec(v_toApplicative_948_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_1007_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___f_959_; lean_object* v___f_960_; lean_object* v___f_961_; lean_object* v___f_962_; lean_object* v___x_963_; lean_object* v___f_964_; lean_object* v___f_965_; lean_object* v___f_966_; lean_object* v___x_968_; 
v___f_959_ = ((lean_object*)(l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__1));
v___f_960_ = ((lean_object*)(l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__2));
lean_inc_ref(v_toFunctor_952_);
v___f_961_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_961_, 0, v_toFunctor_952_);
v___f_962_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_962_, 0, v_toFunctor_952_);
v___x_963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_963_, 0, v___f_961_);
lean_ctor_set(v___x_963_, 1, v___f_962_);
v___f_964_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_964_, 0, v_toSeqRight_955_);
v___f_965_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_965_, 0, v_toSeqLeft_954_);
v___f_966_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_966_, 0, v_toSeq_953_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 4, v___f_964_);
lean_ctor_set(v___x_957_, 3, v___f_965_);
lean_ctor_set(v___x_957_, 2, v___f_966_);
lean_ctor_set(v___x_957_, 1, v___f_959_);
lean_ctor_set(v___x_957_, 0, v___x_963_);
v___x_968_ = v___x_957_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v___x_963_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v___f_959_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v___f_966_);
lean_ctor_set(v_reuseFailAlloc_1006_, 3, v___f_965_);
lean_ctor_set(v_reuseFailAlloc_1006_, 4, v___f_964_);
v___x_968_ = v_reuseFailAlloc_1006_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
lean_object* v___x_970_; 
if (v_isShared_951_ == 0)
{
lean_ctor_set(v___x_950_, 1, v___f_960_);
lean_ctor_set(v___x_950_, 0, v___x_968_);
v___x_970_ = v___x_950_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v___x_968_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v___f_960_);
v___x_970_ = v_reuseFailAlloc_1005_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
lean_object* v___x_971_; lean_object* v_toApplicative_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_1003_; 
v___x_971_ = l_StateRefT_x27_instMonad___redArg(v___x_970_);
v_toApplicative_972_ = lean_ctor_get(v___x_971_, 0);
v_isSharedCheck_1003_ = !lean_is_exclusive(v___x_971_);
if (v_isSharedCheck_1003_ == 0)
{
lean_object* v_unused_1004_; 
v_unused_1004_ = lean_ctor_get(v___x_971_, 1);
lean_dec(v_unused_1004_);
v___x_974_ = v___x_971_;
v_isShared_975_ = v_isSharedCheck_1003_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_toApplicative_972_);
lean_dec(v___x_971_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_1003_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v_toFunctor_976_; lean_object* v_toSeq_977_; lean_object* v_toSeqLeft_978_; lean_object* v_toSeqRight_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_1001_; 
v_toFunctor_976_ = lean_ctor_get(v_toApplicative_972_, 0);
v_toSeq_977_ = lean_ctor_get(v_toApplicative_972_, 2);
v_toSeqLeft_978_ = lean_ctor_get(v_toApplicative_972_, 3);
v_toSeqRight_979_ = lean_ctor_get(v_toApplicative_972_, 4);
v_isSharedCheck_1001_ = !lean_is_exclusive(v_toApplicative_972_);
if (v_isSharedCheck_1001_ == 0)
{
lean_object* v_unused_1002_; 
v_unused_1002_ = lean_ctor_get(v_toApplicative_972_, 1);
lean_dec(v_unused_1002_);
v___x_981_ = v_toApplicative_972_;
v_isShared_982_ = v_isSharedCheck_1001_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_toSeqRight_979_);
lean_inc(v_toSeqLeft_978_);
lean_inc(v_toSeq_977_);
lean_inc(v_toFunctor_976_);
lean_dec(v_toApplicative_972_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_1001_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___f_983_; lean_object* v___f_984_; lean_object* v___f_985_; lean_object* v___f_986_; lean_object* v___x_987_; lean_object* v___f_988_; lean_object* v___f_989_; lean_object* v___f_990_; lean_object* v___x_992_; 
v___f_983_ = ((lean_object*)(l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__3));
v___f_984_ = ((lean_object*)(l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___closed__4));
lean_inc_ref(v_toFunctor_976_);
v___f_985_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_985_, 0, v_toFunctor_976_);
v___f_986_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_986_, 0, v_toFunctor_976_);
v___x_987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_987_, 0, v___f_985_);
lean_ctor_set(v___x_987_, 1, v___f_986_);
v___f_988_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_988_, 0, v_toSeqRight_979_);
v___f_989_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_989_, 0, v_toSeqLeft_978_);
v___f_990_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_990_, 0, v_toSeq_977_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 4, v___f_988_);
lean_ctor_set(v___x_981_, 3, v___f_989_);
lean_ctor_set(v___x_981_, 2, v___f_990_);
lean_ctor_set(v___x_981_, 1, v___f_983_);
lean_ctor_set(v___x_981_, 0, v___x_987_);
v___x_992_ = v___x_981_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v___x_987_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v___f_983_);
lean_ctor_set(v_reuseFailAlloc_1000_, 2, v___f_990_);
lean_ctor_set(v_reuseFailAlloc_1000_, 3, v___f_989_);
lean_ctor_set(v_reuseFailAlloc_1000_, 4, v___f_988_);
v___x_992_ = v_reuseFailAlloc_1000_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
lean_object* v___x_994_; 
if (v_isShared_975_ == 0)
{
lean_ctor_set(v___x_974_, 1, v___f_984_);
lean_ctor_set(v___x_974_, 0, v___x_992_);
v___x_994_ = v___x_974_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_999_; 
v_reuseFailAlloc_999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_999_, 0, v___x_992_);
lean_ctor_set(v_reuseFailAlloc_999_, 1, v___f_984_);
v___x_994_ = v_reuseFailAlloc_999_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_20985__overap_997_; lean_object* v___x_998_; 
v___x_995_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0);
v___x_996_ = l_instInhabitedOfMonad___redArg(v___x_994_, v___x_995_);
v___x_20985__overap_997_ = lean_panic_fn_borrowed(v___x_996_, v_msg_940_);
lean_dec(v___x_996_);
lean_inc(v___y_944_);
lean_inc_ref(v___y_943_);
lean_inc(v___y_942_);
lean_inc_ref(v___y_941_);
v___x_998_ = lean_apply_5(v___x_20985__overap_997_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_998_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_998_);
lean_dec_ref(v___x_998_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg___boxed(lean_object* v_msg_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v_res_1017_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg(v_msg_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_);
v_res_1017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1017_, 0, _res.v0);
}
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__13(lean_object* v_xs_1018_, size_t v_sz_1019_, size_t v_i_1020_, lean_object* v_bs_1021_){
_start:
{
uint8_t v___x_1022_; 
v___x_1022_ = lean_usize_dec_lt(v_i_1020_, v_sz_1019_);
if (v___x_1022_ == 0)
{
return v_bs_1021_;
}
else
{
lean_object* v___x_1023_; lean_object* v_v_1024_; lean_object* v___x_1025_; lean_object* v_bs_x27_1026_; lean_object* v___x_1027_; size_t v___x_1028_; size_t v___x_1029_; lean_object* v___x_1030_; 
v___x_1023_ = l_Lean_instInhabitedExpr;
v_v_1024_ = lean_array_uget(v_bs_1021_, v_i_1020_);
v___x_1025_ = lean_unsigned_to_nat(0u);
v_bs_x27_1026_ = lean_array_uset(v_bs_1021_, v_i_1020_, v___x_1025_);
v___x_1027_ = lean_array_get_borrowed(v___x_1023_, v_xs_1018_, v_v_1024_);
lean_dec(v_v_1024_);
v___x_1028_ = ((size_t)1ULL);
v___x_1029_ = lean_usize_add(v_i_1020_, v___x_1028_);
lean_inc(v___x_1027_);
v___x_1030_ = lean_array_uset(v_bs_x27_1026_, v_i_1020_, v___x_1027_);
v_i_1020_ = v___x_1029_;
v_bs_1021_ = v___x_1030_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__13___boxed(lean_object* v_xs_1032_, lean_object* v_sz_1033_, lean_object* v_i_1034_, lean_object* v_bs_1035_){
_start:
{
size_t v_sz_boxed_1036_; size_t v_i_boxed_1037_; lean_object* v_res_1038_; 
v_sz_boxed_1036_ = lean_unbox_usize(v_sz_1033_);
lean_dec(v_sz_1033_);
v_i_boxed_1037_ = lean_unbox_usize(v_i_1034_);
lean_dec(v_i_1034_);
v_res_1038_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__13(v_xs_1032_, v_sz_boxed_1036_, v_i_boxed_1037_, v_bs_1035_);
lean_dec_ref(v_xs_1032_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___redArg(lean_object* v_xs_1039_, lean_object* v_f_1040_, lean_object* v_as_1041_, lean_object* v_bs_1042_, lean_object* v_i_1043_, lean_object* v_cs_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = lean_array_get_size(v_as_1041_);
v___x_1051_ = lean_nat_dec_lt(v_i_1043_, v___x_1050_);
if (v___x_1051_ == 0)
{
uint8_t v_tag_1052_; 
lean_dec(v_i_1043_);
lean_dec_ref(v_f_1040_);
v_tag_1052_ = 0;
struct lean_results_1 _res = {v_cs_1044_, v_tag_1052_};
return _res;
}
else
{
lean_object* v___x_1053_; uint8_t v___x_1054_; 
v___x_1053_ = lean_array_get_size(v_bs_1042_);
v___x_1054_ = lean_nat_dec_lt(v_i_1043_, v___x_1053_);
if (v___x_1054_ == 0)
{
uint8_t v_tag_1055_; 
lean_dec(v_i_1043_);
lean_dec_ref(v_f_1040_);
v_tag_1055_ = 0;
struct lean_results_1 _res = {v_cs_1044_, v_tag_1055_};
return _res;
}
else
{
lean_object* v_a_1056_; lean_object* v_b_1057_; size_t v_sz_1058_; size_t v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v_a_1056_ = lean_array_fget_borrowed(v_as_1041_, v_i_1043_);
v_b_1057_ = lean_array_fget_borrowed(v_bs_1042_, v_i_1043_);
v_sz_1058_ = lean_array_size(v_b_1057_);
v___x_1059_ = ((size_t)0ULL);
lean_inc(v_b_1057_);
v___x_1060_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__13(v_xs_1039_, v_sz_1058_, v___x_1059_, v_b_1057_);
lean_inc_ref(v_f_1040_);
lean_inc(v___y_1048_);
lean_inc_ref(v___y_1047_);
lean_inc(v___y_1046_);
lean_inc_ref(v___y_1045_);
lean_inc(v_a_1056_);
v___x_1061_ = lean_apply_7(v_f_1040_, v_a_1056_, v___x_1060_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, lean_box(0));
if (lean_ptr_tag(v___x_1061_) == 0)
{
lean_object* v_a_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v_a_1062_ = lean_ctor_get(v___x_1061_, 0);
lean_inc(v_a_1062_);
lean_dec_ref_known(v___x_1061_, 1);
v___x_1063_ = lean_unsigned_to_nat(1u);
v___x_1064_ = lean_nat_add(v_i_1043_, v___x_1063_);
lean_dec(v_i_1043_);
v___x_1065_ = lean_array_push(v_cs_1044_, v_a_1062_);
v_i_1043_ = v___x_1064_;
v_cs_1044_ = v___x_1065_;
goto _start;
}
else
{
lean_object* v_a_1068_; uint8_t v_tag_1069_; 
lean_dec_ref(v_cs_1044_);
lean_dec(v_i_1043_);
lean_dec_ref(v_f_1040_);
v_a_1068_ = lean_ctor_get(v___x_1061_, 0);
lean_inc(v_a_1068_);
lean_dec_ref_known(v___x_1061_, 1);
v_tag_1069_ = 1;
struct lean_results_1 _res = {v_a_1068_, v_tag_1069_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___redArg___boxed(lean_object* v_xs_1070_, lean_object* v_f_1071_, lean_object* v_as_1072_, lean_object* v_bs_1073_, lean_object* v_i_1074_, lean_object* v_cs_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v_res_1081_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___redArg(v_xs_1070_, v_f_1071_, v_as_1072_, v_bs_1073_, v_i_1074_, v_cs_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec_ref(v_bs_1073_);
lean_dec_ref(v_as_1072_);
lean_dec_ref(v_xs_1070_);
return v_res_1081_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1085_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__2));
v___x_1086_ = lean_unsigned_to_nat(2u);
v___x_1087_ = lean_unsigned_to_nat(73u);
v___x_1088_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__1));
v___x_1089_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__0));
v___x_1090_ = l_mkPanicMessageWithDecl(v___x_1089_, v___x_1088_, v___x_1087_, v___x_1086_, v___x_1085_);
return v___x_1090_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1092_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__4));
v___x_1093_ = lean_unsigned_to_nat(2u);
v___x_1094_ = lean_unsigned_to_nat(74u);
v___x_1095_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__1));
v___x_1096_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__0));
v___x_1097_ = l_mkPanicMessageWithDecl(v___x_1096_, v___x_1095_, v___x_1094_, v___x_1093_, v___x_1092_);
return v___x_1097_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg(lean_object* v_f_1100_, lean_object* v_positions_1101_, lean_object* v_ys_1102_, lean_object* v_xs_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; uint8_t v___x_1111_; 
v___x_1109_ = lean_array_get_size(v_positions_1101_);
v___x_1110_ = lean_array_get_size(v_ys_1102_);
v___x_1111_ = lean_nat_dec_eq(v___x_1109_, v___x_1110_);
if (v___x_1111_ == 0)
{
lean_object* v___x_1112_; 
lean_dec_ref(v_f_1100_);
v___x_1112_ = lean_obj_once(&l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__3, &l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__3_once, _init_l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__3);
return l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg(v___x_1112_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
}
else
{
lean_object* v___x_1115_; lean_object* v___x_1116_; uint8_t v___x_1117_; 
v___x_1115_ = l_Lean_Elab_Structural_Positions_numIndices(v_positions_1101_);
v___x_1116_ = lean_array_get_size(v_xs_1103_);
v___x_1117_ = lean_nat_dec_eq(v___x_1115_, v___x_1116_);
lean_dec(v___x_1115_);
if (v___x_1117_ == 0)
{
lean_object* v___x_1118_; 
lean_dec_ref(v_f_1100_);
v___x_1118_ = lean_obj_once(&l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__5, &l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__5_once, _init_l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__5);
return l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg(v___x_1118_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
}
else
{
lean_object* v___x_1121_; lean_object* v___x_1122_; 
v___x_1121_ = lean_unsigned_to_nat(0u);
v___x_1122_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__6));
return l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___redArg(v_xs_1103_, v_f_1100_, v_ys_1102_, v_positions_1101_, v___x_1121_, v___x_1122_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___boxed(lean_object* v_f_1125_, lean_object* v_positions_1126_, lean_object* v_ys_1127_, lean_object* v_xs_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
lean_object* v_res_1134_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg(v_f_1125_, v_positions_1126_, v_ys_1127_, v_xs_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_);
v_res_1134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1134_, 0, _res.v0);
}
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
lean_dec_ref(v_xs_1128_);
lean_dec_ref(v_ys_1127_);
lean_dec_ref(v_positions_1126_);
return v_res_1134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___redArg(lean_object* v___x_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_funTypes_1138_, size_t v_sz_1139_, size_t v_i_1140_, lean_object* v_bs_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
uint8_t v___x_1147_; 
v___x_1147_ = lean_usize_dec_lt(v_i_1140_, v_sz_1139_);
if (v___x_1147_ == 0)
{
uint8_t v_tag_1148_; 
lean_dec_ref(v_funTypes_1138_);
lean_dec_ref(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec_ref(v___x_1135_);
v_tag_1148_ = 0;
struct lean_results_1 _res = {v_bs_1141_, v_tag_1148_};
return _res;
}
else
{
lean_object* v_v_1149_; lean_object* v_fst_1150_; lean_object* v_snd_1151_; lean_object* v___x_1152_; lean_object* v_bs_x27_1153_; lean_object* v___x_1154_; lean_object* v___y_1155_; uint8_t v___y_1156_; 
v_v_1149_ = lean_array_uget_borrowed(v_bs_1141_, v_i_1140_);
v_fst_1150_ = lean_ctor_get(v_v_1149_, 0);
lean_inc(v_fst_1150_);
v_snd_1151_ = lean_ctor_get(v_v_1149_, 1);
lean_inc(v_snd_1151_);
v___x_1152_ = lean_unsigned_to_nat(0u);
v_bs_x27_1153_ = lean_array_uset(v_bs_1141_, v_i_1140_, v___x_1152_);
v___x_1154_ = lean_usize_to_nat(v_i_1140_);
lean_inc_ref(v_funTypes_1138_);
lean_inc_ref(v_a_1137_);
lean_inc_ref(v_a_1136_);
lean_inc_ref(v___x_1135_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnApp(v___x_1135_, v___x_1154_, v_a_1136_, v_a_1137_, v_funTypes_1138_, v_fst_1150_, v_snd_1151_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
size_t v___x_1157_; size_t v___x_1158_; lean_object* v___x_1159_; 
v___x_1157_ = ((size_t)1ULL);
v___x_1158_ = lean_usize_add(v_i_1140_, v___x_1157_);
v___x_1159_ = lean_array_uset(v_bs_x27_1153_, v_i_1140_, v___y_1155_);
v_i_1140_ = v___x_1158_;
v_bs_1141_ = v___x_1159_;
goto _start;
}
else
{
uint8_t v_tag_1162_; 
lean_dec_ref(v_bs_x27_1153_);
lean_dec_ref(v_funTypes_1138_);
lean_dec_ref(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec_ref(v___x_1135_);
v_tag_1162_ = 1;
struct lean_results_1 _res = {v___y_1155_, v_tag_1162_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___redArg___boxed(lean_object* v___x_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_funTypes_1166_, lean_object* v_sz_1167_, lean_object* v_i_1168_, lean_object* v_bs_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_){
_start:
{
size_t v_sz_boxed_1175_; size_t v_i_boxed_1176_; lean_object* v_res_1177_; 
v_sz_boxed_1175_ = lean_unbox_usize(v_sz_1167_);
lean_dec(v_sz_1167_);
v_i_boxed_1176_ = lean_unbox_usize(v_i_1168_);
lean_dec(v_i_1168_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___redArg(v___x_1163_, v_a_1164_, v_a_1165_, v_funTypes_1166_, v_sz_boxed_1175_, v_i_boxed_1176_, v_bs_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
v_res_1177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1177_, 0, _res.v0);
}
lean_dec(v___y_1173_);
lean_dec_ref(v___y_1172_);
lean_dec(v___y_1171_);
lean_dec_ref(v___y_1170_);
return v_res_1177_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__2(void){
_start:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1181_ = lean_box(0);
v___x_1182_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__1));
v___x_1183_ = l_Lean_Expr_const___override(v___x_1182_, v___x_1181_);
return v___x_1183_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__4(void){
_start:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
v___x_1185_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__3));
v___x_1186_ = l_Lean_stringToMessageData(v___x_1185_);
return v___x_1186_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__6(void){
_start:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1188_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__5));
v___x_1189_ = l_Lean_stringToMessageData(v___x_1188_);
return v___x_1189_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__8(void){
_start:
{
lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1191_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__7));
v___x_1192_ = l_Lean_stringToMessageData(v___x_1191_);
return v___x_1192_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__10(void){
_start:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; 
v___x_1194_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__9));
v___x_1195_ = l_Lean_stringToMessageData(v___x_1194_);
return v___x_1195_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__12(void){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; 
v___x_1197_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__11));
v___x_1198_ = l_Lean_stringToMessageData(v___x_1197_);
return v___x_1198_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2(lean_object* v_recArgInfos_1199_, lean_object* v_a_1200_, lean_object* v___x_1201_, size_t v___x_1202_, lean_object* v_fixedParamPerms_1203_, lean_object* v_xs_1204_, lean_object* v___x_1205_, lean_object* v_preDefs_1206_, lean_object* v_numIndices_1207_, lean_object* v___f_1208_, lean_object* v___x_1209_, uint8_t v_a_1210_, lean_object* v___x_1211_, lean_object* v___f_1212_, lean_object* v_funTypes_1213_, lean_object* v_motives_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___y_1241_; lean_object* v_FArgs_1242_; lean_object* v___y_1243_; lean_object* v___y_1244_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1292_; lean_object* v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1295_; lean_object* v___y_1296_; lean_object* v___y_1297_; lean_object* v___x_1337_; 
lean_inc_ref(v___f_1212_);
lean_inc(v___y_1218_);
lean_inc_ref(v___y_1217_);
lean_inc(v___y_1216_);
lean_inc_ref(v___y_1215_);
v___x_1337_ = lean_apply_5(v___f_1212_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, lean_box(0));
if (lean_ptr_tag(v___x_1337_) == 0)
{
lean_object* v_a_1338_; uint8_t v___x_1339_; 
v_a_1338_ = lean_ctor_get(v___x_1337_, 0);
lean_inc(v_a_1338_);
lean_dec_ref_known(v___x_1337_, 1);
v___x_1339_ = lean_unbox(v_a_1338_);
lean_dec(v_a_1338_);
if (v___x_1339_ == 0)
{
goto v___jp_1316_;
}
else
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___y_1352_; uint8_t v___y_1353_; 
v___x_1340_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__10, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__10);
lean_inc_ref(v_funTypes_1213_);
v___x_1341_ = lean_array_to_list(v_funTypes_1213_);
v___x_1342_ = lean_box(0);
v___x_1343_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(v___x_1341_, v___x_1342_);
v___x_1344_ = l_Lean_MessageData_ofList(v___x_1343_);
v___x_1345_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1340_);
lean_ctor_set(v___x_1345_, 1, v___x_1344_);
v___x_1346_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__12, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__12_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__12);
v___x_1347_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1347_, 0, v___x_1345_);
lean_ctor_set(v___x_1347_, 1, v___x_1346_);
lean_inc_ref(v_motives_1214_);
v___x_1348_ = lean_array_to_list(v_motives_1214_);
v___x_1349_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(v___x_1348_, v___x_1342_);
v___x_1350_ = l_Lean_MessageData_ofList(v___x_1349_);
v___x_1351_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1347_);
lean_ctor_set(v___x_1351_, 1, v___x_1350_);
lean_inc(v___x_1209_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v___x_1209_, v___x_1351_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
v___y_1352_ = _res.v0;
v___y_1353_ = _res.v1;
}
if (v___y_1353_ == 0)
{
lean_dec(v___y_1352_);
goto v___jp_1316_;
}
else
{
uint8_t v_tag_1354_; 
lean_dec_ref(v_motives_1214_);
lean_dec_ref(v_funTypes_1213_);
lean_dec_ref(v___f_1212_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1354_ = 1;
struct lean_results_1 _res = {v___y_1352_, v_tag_1354_};
return _res;
}
}
}
else
{
lean_object* v_a_1355_; uint8_t v_tag_1356_; 
lean_dec_ref(v_motives_1214_);
lean_dec_ref(v_funTypes_1213_);
lean_dec_ref(v___f_1212_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_a_1355_ = lean_ctor_get(v___x_1337_, 0);
lean_inc(v_a_1355_);
lean_dec_ref_known(v___x_1337_, 1);
v_tag_1356_ = 1;
struct lean_results_1 _res = {v_a_1355_, v_tag_1356_};
return _res;
}
v___jp_1220_:
{
lean_object* v___x_1227_; size_t v_sz_1228_; lean_object* v___y_1229_; uint8_t v___y_1230_; 
v___x_1227_ = l_Array_zip___redArg(v_recArgInfos_1199_, v_a_1200_);
lean_dec_ref(v_recArgInfos_1199_);
v_sz_1228_ = lean_array_size(v___x_1227_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___redArg(v___x_1201_, v___y_1221_, v___y_1222_, v_funTypes_1213_, v_sz_1228_, v___x_1202_, v___x_1227_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_);
v___y_1229_ = _res.v0;
v___y_1230_ = _res.v1;
}
if (v___y_1230_ == 0)
{
lean_object* v___x_1231_; size_t v_sz_1232_; lean_object* v___y_1233_; uint8_t v___y_1234_; 
v___x_1231_ = l_Array_zip___redArg(v_a_1200_, v___y_1229_);
lean_dec(v___y_1229_);
v_sz_1232_ = lean_array_size(v___x_1231_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg(v_fixedParamPerms_1203_, v_xs_1204_, v_sz_1232_, v___x_1202_, v___x_1231_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_);
v___y_1233_ = _res.v0;
v___y_1234_ = _res.v1;
}
if (v___y_1234_ == 0)
{
lean_object* v___x_1235_; lean_object* v___x_1236_; uint8_t v_tag_1237_; 
v___x_1235_ = lean_mk_empty_array_with_capacity(v___x_1205_);
v___x_1236_ = l_Array_zipWithMAux___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__9(v_preDefs_1206_, v___y_1233_, v___x_1205_, v___x_1235_);
lean_dec(v___y_1233_);
lean_dec_ref(v_preDefs_1206_);
v_tag_1237_ = 0;
struct lean_results_1 _res = {v___x_1236_, v_tag_1237_};
return _res;
}
else
{
uint8_t v_tag_1238_; 
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___y_1233_, v_tag_1238_};
return _res;
}
}
else
{
uint8_t v_tag_1239_; 
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v___y_1229_, v_tag_1239_};
return _res;
}
}
v___jp_1240_:
{
lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___y_1255_; uint8_t v___y_1256_; 
lean_inc_ref(v___y_1241_);
lean_inc(v___x_1205_);
v___x_1247_ = lean_apply_1(v___y_1241_, v___x_1205_);
v___x_1248_ = lean_unsigned_to_nat(1u);
v___x_1249_ = lean_nat_add(v_numIndices_1207_, v___x_1248_);
v___x_1250_ = lean_box(0);
v___x_1251_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__2, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__2);
v___x_1252_ = lean_mk_array(v___x_1249_, v___x_1251_);
v___x_1253_ = l_Lean_mkAppN(v___x_1247_, v___x_1252_);
lean_dec_ref(v___x_1252_);
v___x_1254_ = lean_array_get_size(v___x_1201_);
{
struct lean_results_1 _res = l_Lean_Meta_inferArgumentTypesN(v___x_1254_, v___x_1253_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v___y_1255_ = _res.v0;
v___y_1256_ = _res.v1;
}
if (v___y_1256_ == 0)
{
lean_object* v___y_1257_; uint8_t v___y_1258_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg(v___f_1208_, v___x_1201_, v___y_1255_, v_FArgs_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
lean_dec_ref(v_FArgs_1242_);
lean_dec(v___y_1255_);
if (v___y_1258_ == 0)
{
lean_object* v_toCold_1259_; lean_object* v_options_1260_; uint8_t v_hasTrace_1261_; 
v_toCold_1259_ = lean_ctor_get(v___y_1245_, 0);
v_options_1260_ = lean_ctor_get(v_toCold_1259_, 2);
v_hasTrace_1261_ = lean_ctor_get_uint8(v_options_1260_, sizeof(void*)*1);
if (v_hasTrace_1261_ == 0)
{
lean_dec(v___x_1209_);
v___y_1221_ = v___y_1241_;
v___y_1222_ = v___y_1257_;
v___y_1223_ = v___y_1243_;
v___y_1224_ = v___y_1244_;
v___y_1225_ = v___y_1245_;
v___y_1226_ = v___y_1246_;
goto v___jp_1220_;
}
else
{
lean_object* v_inheritedTraceOptions_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; uint8_t v___x_1265_; 
v_inheritedTraceOptions_1262_ = lean_ctor_get(v_toCold_1259_, 11);
v___x_1263_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__1));
lean_inc(v___x_1209_);
v___x_1264_ = l_Lean_Name_append(v___x_1263_, v___x_1209_);
v___x_1265_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1262_, v_options_1260_, v___x_1264_);
lean_dec(v___x_1264_);
if (v___x_1265_ == 0)
{
lean_dec(v___x_1209_);
v___y_1221_ = v___y_1241_;
v___y_1222_ = v___y_1257_;
v___y_1223_ = v___y_1243_;
v___y_1224_ = v___y_1244_;
v___y_1225_ = v___y_1245_;
v___y_1226_ = v___y_1246_;
goto v___jp_1220_;
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___y_1271_; uint8_t v___y_1272_; 
v___x_1266_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__4);
lean_inc(v___y_1257_);
v___x_1267_ = lean_array_to_list(v___y_1257_);
v___x_1268_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(v___x_1267_, v___x_1250_);
v___x_1269_ = l_Lean_MessageData_ofList(v___x_1268_);
v___x_1270_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1270_, 0, v___x_1266_);
lean_ctor_set(v___x_1270_, 1, v___x_1269_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v___x_1209_, v___x_1270_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v___y_1271_ = _res.v0;
v___y_1272_ = _res.v1;
}
if (v___y_1272_ == 0)
{
lean_dec(v___y_1271_);
v___y_1221_ = v___y_1241_;
v___y_1222_ = v___y_1257_;
v___y_1223_ = v___y_1243_;
v___y_1224_ = v___y_1244_;
v___y_1225_ = v___y_1245_;
v___y_1226_ = v___y_1246_;
goto v___jp_1220_;
}
else
{
uint8_t v_tag_1273_; 
lean_dec(v___y_1257_);
lean_dec_ref(v___y_1241_);
lean_dec_ref(v_funTypes_1213_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1273_ = 1;
struct lean_results_1 _res = {v___y_1271_, v_tag_1273_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1274_; 
lean_dec_ref(v___y_1241_);
lean_dec_ref(v_funTypes_1213_);
lean_dec(v___x_1209_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1274_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1274_};
return _res;
}
}
else
{
uint8_t v_tag_1275_; 
lean_dec_ref(v_FArgs_1242_);
lean_dec_ref(v___y_1241_);
lean_dec_ref(v_funTypes_1213_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1275_ = 1;
struct lean_results_1 _res = {v___y_1255_, v_tag_1275_};
return _res;
}
}
v___jp_1276_:
{
if (v_a_1210_ == 0)
{
lean_object* v___x_1283_; lean_object* v_levelParams_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; size_t v_sz_1287_; lean_object* v___y_1288_; uint8_t v___y_1289_; 
v___x_1283_ = lean_array_get_borrowed(v___x_1211_, v_preDefs_1206_, v___x_1205_);
v_levelParams_1284_ = lean_ctor_get(v___x_1283_, 1);
v___x_1285_ = lean_box(0);
lean_inc(v_levelParams_1284_);
v___x_1286_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__15(v_levelParams_1284_, v___x_1285_);
v_sz_1287_ = lean_array_size(v___y_1278_);
lean_inc_ref(v_preDefs_1206_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg(v_preDefs_1206_, v_xs_1204_, v_a_1210_, v___x_1286_, v_sz_1287_, v___x_1202_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
if (v___y_1289_ == 0)
{
v___y_1241_ = v___y_1277_;
v_FArgs_1242_ = v___y_1288_;
v___y_1243_ = v___y_1279_;
v___y_1244_ = v___y_1280_;
v___y_1245_ = v___y_1281_;
v___y_1246_ = v___y_1282_;
goto v___jp_1240_;
}
else
{
uint8_t v_tag_1290_; 
lean_dec_ref(v___y_1277_);
lean_dec_ref(v_funTypes_1213_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1290_ = 1;
struct lean_results_1 _res = {v___y_1288_, v_tag_1290_};
return _res;
}
}
else
{
v___y_1241_ = v___y_1277_;
v_FArgs_1242_ = v___y_1278_;
v___y_1243_ = v___y_1279_;
v___y_1244_ = v___y_1280_;
v___y_1245_ = v___y_1281_;
v___y_1246_ = v___y_1282_;
goto v___jp_1240_;
}
}
v___jp_1291_:
{
size_t v_sz_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; 
v_sz_1298_ = lean_array_size(v_recArgInfos_1199_);
lean_inc_ref(v___y_1292_);
lean_inc_ref(v_preDefs_1206_);
lean_inc_ref(v___x_1201_);
lean_inc_ref_n(v_recArgInfos_1199_, 2);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg(v_a_1210_, v_a_1200_, v___y_1293_, v_recArgInfos_1199_, v___x_1201_, v_preDefs_1206_, v___y_1292_, v_sz_1298_, v___x_1202_, v_recArgInfos_1199_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
lean_dec_ref(v___y_1293_);
if (v___y_1300_ == 0)
{
lean_object* v___x_1301_; 
lean_inc(v___y_1297_);
lean_inc_ref(v___y_1296_);
lean_inc(v___y_1295_);
lean_inc_ref(v___y_1294_);
v___x_1301_ = lean_apply_5(v___f_1212_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, lean_box(0));
if (lean_ptr_tag(v___x_1301_) == 0)
{
lean_object* v_a_1302_; uint8_t v___x_1303_; 
v_a_1302_ = lean_ctor_get(v___x_1301_, 0);
lean_inc(v_a_1302_);
lean_dec_ref_known(v___x_1301_, 1);
v___x_1303_ = lean_unbox(v_a_1302_);
lean_dec(v_a_1302_);
if (v___x_1303_ == 0)
{
v___y_1277_ = v___y_1292_;
v___y_1278_ = v___y_1299_;
v___y_1279_ = v___y_1294_;
v___y_1280_ = v___y_1295_;
v___y_1281_ = v___y_1296_;
v___y_1282_ = v___y_1297_;
goto v___jp_1276_;
}
else
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___y_1310_; uint8_t v___y_1311_; 
v___x_1304_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__6, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__6);
lean_inc(v___y_1299_);
v___x_1305_ = lean_array_to_list(v___y_1299_);
v___x_1306_ = lean_box(0);
v___x_1307_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(v___x_1305_, v___x_1306_);
v___x_1308_ = l_Lean_MessageData_ofList(v___x_1307_);
v___x_1309_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1304_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
lean_inc(v___x_1209_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v___x_1209_, v___x_1309_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_dec(v___y_1310_);
v___y_1277_ = v___y_1292_;
v___y_1278_ = v___y_1299_;
v___y_1279_ = v___y_1294_;
v___y_1280_ = v___y_1295_;
v___y_1281_ = v___y_1296_;
v___y_1282_ = v___y_1297_;
goto v___jp_1276_;
}
else
{
uint8_t v_tag_1312_; 
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1292_);
lean_dec_ref(v_funTypes_1213_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1312_ = 1;
struct lean_results_1 _res = {v___y_1310_, v_tag_1312_};
return _res;
}
}
}
else
{
lean_object* v_a_1313_; uint8_t v_tag_1314_; 
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1292_);
lean_dec_ref(v_funTypes_1213_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_a_1313_ = lean_ctor_get(v___x_1301_, 0);
lean_inc(v_a_1313_);
lean_dec_ref_known(v___x_1301_, 1);
v_tag_1314_ = 1;
struct lean_results_1 _res = {v_a_1313_, v_tag_1314_};
return _res;
}
}
else
{
uint8_t v_tag_1315_; 
lean_dec_ref(v___y_1292_);
lean_dec_ref(v_funTypes_1213_);
lean_dec_ref(v___f_1212_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1315_ = 1;
struct lean_results_1 _res = {v___y_1299_, v_tag_1315_};
return _res;
}
}
v___jp_1316_:
{
lean_object* v___y_1317_; uint8_t v___y_1318_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnConst(v_recArgInfos_1199_, v___x_1201_, v_motives_1214_, v_a_1210_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
v___y_1317_ = _res.v0;
v___y_1318_ = _res.v1;
}
lean_dec_ref(v_motives_1214_);
if (v___y_1318_ == 0)
{
lean_object* v___y_1319_; uint8_t v___y_1320_; 
lean_inc(v___y_1317_);
lean_inc_ref(v___x_1201_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_inferBRecOnFTypes(v_recArgInfos_1199_, v___x_1201_, v___y_1317_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
v___y_1319_ = _res.v0;
v___y_1320_ = _res.v1;
}
if (v___y_1320_ == 0)
{
lean_object* v___x_1321_; 
lean_inc_ref(v___f_1212_);
lean_inc(v___y_1218_);
lean_inc_ref(v___y_1217_);
lean_inc(v___y_1216_);
lean_inc_ref(v___y_1215_);
v___x_1321_ = lean_apply_5(v___f_1212_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, lean_box(0));
if (lean_ptr_tag(v___x_1321_) == 0)
{
lean_object* v_a_1322_; uint8_t v___x_1323_; 
v_a_1322_ = lean_ctor_get(v___x_1321_, 0);
lean_inc(v_a_1322_);
lean_dec_ref_known(v___x_1321_, 1);
v___x_1323_ = lean_unbox(v_a_1322_);
lean_dec(v_a_1322_);
if (v___x_1323_ == 0)
{
v___y_1292_ = v___y_1317_;
v___y_1293_ = v___y_1319_;
v___y_1294_ = v___y_1215_;
v___y_1295_ = v___y_1216_;
v___y_1296_ = v___y_1217_;
v___y_1297_ = v___y_1218_;
goto v___jp_1291_;
}
else
{
lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___y_1330_; uint8_t v___y_1331_; 
v___x_1324_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___closed__8);
lean_inc(v___y_1319_);
v___x_1325_ = lean_array_to_list(v___y_1319_);
v___x_1326_ = lean_box(0);
v___x_1327_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(v___x_1325_, v___x_1326_);
v___x_1328_ = l_Lean_MessageData_ofList(v___x_1327_);
v___x_1329_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1324_);
lean_ctor_set(v___x_1329_, 1, v___x_1328_);
lean_inc(v___x_1209_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v___x_1209_, v___x_1329_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
if (v___y_1331_ == 0)
{
lean_dec(v___y_1330_);
v___y_1292_ = v___y_1317_;
v___y_1293_ = v___y_1319_;
v___y_1294_ = v___y_1215_;
v___y_1295_ = v___y_1216_;
v___y_1296_ = v___y_1217_;
v___y_1297_ = v___y_1218_;
goto v___jp_1291_;
}
else
{
uint8_t v_tag_1332_; 
lean_dec(v___y_1319_);
lean_dec(v___y_1317_);
lean_dec_ref(v_funTypes_1213_);
lean_dec_ref(v___f_1212_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1332_ = 1;
struct lean_results_1 _res = {v___y_1330_, v_tag_1332_};
return _res;
}
}
}
else
{
lean_object* v_a_1333_; uint8_t v_tag_1334_; 
lean_dec(v___y_1319_);
lean_dec(v___y_1317_);
lean_dec_ref(v_funTypes_1213_);
lean_dec_ref(v___f_1212_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_a_1333_ = lean_ctor_get(v___x_1321_, 0);
lean_inc(v_a_1333_);
lean_dec_ref_known(v___x_1321_, 1);
v_tag_1334_ = 1;
struct lean_results_1 _res = {v_a_1333_, v_tag_1334_};
return _res;
}
}
else
{
uint8_t v_tag_1335_; 
lean_dec(v___y_1317_);
lean_dec_ref(v_funTypes_1213_);
lean_dec_ref(v___f_1212_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1335_ = 1;
struct lean_results_1 _res = {v___y_1319_, v_tag_1335_};
return _res;
}
}
else
{
uint8_t v_tag_1336_; 
lean_dec_ref(v_funTypes_1213_);
lean_dec_ref(v___f_1212_);
lean_dec(v___x_1209_);
lean_dec_ref(v___f_1208_);
lean_dec_ref(v_preDefs_1206_);
lean_dec(v___x_1205_);
lean_dec_ref(v_xs_1204_);
lean_dec_ref(v_fixedParamPerms_1203_);
lean_dec_ref(v___x_1201_);
lean_dec_ref(v_recArgInfos_1199_);
v_tag_1336_ = 1;
struct lean_results_1 _res = {v___y_1317_, v_tag_1336_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___boxed(lean_object** _args){
lean_object* v_recArgInfos_1357_ = _args[0];
lean_object* v_a_1358_ = _args[1];
lean_object* v___x_1359_ = _args[2];
lean_object* v___x_1360_ = _args[3];
lean_object* v_fixedParamPerms_1361_ = _args[4];
lean_object* v_xs_1362_ = _args[5];
lean_object* v___x_1363_ = _args[6];
lean_object* v_preDefs_1364_ = _args[7];
lean_object* v_numIndices_1365_ = _args[8];
lean_object* v___f_1366_ = _args[9];
lean_object* v___x_1367_ = _args[10];
lean_object* v_a_1368_ = _args[11];
lean_object* v___x_1369_ = _args[12];
lean_object* v___f_1370_ = _args[13];
lean_object* v_funTypes_1371_ = _args[14];
lean_object* v_motives_1372_ = _args[15];
lean_object* v___y_1373_ = _args[16];
lean_object* v___y_1374_ = _args[17];
lean_object* v___y_1375_ = _args[18];
lean_object* v___y_1376_ = _args[19];
lean_object* v___y_1377_ = _args[20];
_start:
{
size_t v___x_25767__boxed_1378_; uint8_t v_a_25771__boxed_1379_; lean_object* v_res_1380_; 
v___x_25767__boxed_1378_ = lean_unbox_usize(v___x_1360_);
lean_dec(v___x_1360_);
v_a_25771__boxed_1379_ = lean_unbox(v_a_1368_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2(v_recArgInfos_1357_, v_a_1358_, v___x_1359_, v___x_25767__boxed_1378_, v_fixedParamPerms_1361_, v_xs_1362_, v___x_1363_, v_preDefs_1364_, v_numIndices_1365_, v___f_1366_, v___x_1367_, v_a_25771__boxed_1379_, v___x_1369_, v___f_1370_, v_funTypes_1371_, v_motives_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_);
v_res_1380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1380_, 0, _res.v0);
}
lean_dec(v___y_1376_);
lean_dec_ref(v___y_1375_);
lean_dec(v___y_1374_);
lean_dec_ref(v___y_1373_);
lean_dec_ref(v___x_1369_);
lean_dec(v_numIndices_1365_);
lean_dec_ref(v_a_1358_);
return v_res_1380_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___redArg(lean_object* v_a_1381_, lean_object* v_funTypes_1382_, size_t v_sz_1383_, size_t v_i_1384_, lean_object* v_bs_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
uint8_t v___x_1391_; 
v___x_1391_ = lean_usize_dec_lt(v_i_1384_, v_sz_1383_);
if (v___x_1391_ == 0)
{
uint8_t v_tag_1392_; 
v_tag_1392_ = 0;
struct lean_results_1 _res = {v_bs_1385_, v_tag_1392_};
return _res;
}
else
{
lean_object* v___x_1393_; lean_object* v_v_1394_; lean_object* v___x_1395_; lean_object* v_bs_x27_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___y_1400_; uint8_t v___y_1401_; 
v___x_1393_ = l_Lean_instInhabitedExpr;
v_v_1394_ = lean_array_uget(v_bs_1385_, v_i_1384_);
v___x_1395_ = lean_unsigned_to_nat(0u);
v_bs_x27_1396_ = lean_array_uset(v_bs_1385_, v_i_1384_, v___x_1395_);
v___x_1397_ = lean_usize_to_nat(v_i_1384_);
v___x_1398_ = lean_array_get_borrowed(v___x_1393_, v_a_1381_, v___x_1397_);
v___x_1399_ = lean_array_get_borrowed(v___x_1393_, v_funTypes_1382_, v___x_1397_);
lean_dec(v___x_1397_);
lean_inc(v___x_1399_);
lean_inc(v___x_1398_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkIndPredBRecOnMotive(v_v_1394_, v___x_1398_, v___x_1399_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_);
v___y_1400_ = _res.v0;
v___y_1401_ = _res.v1;
}
if (v___y_1401_ == 0)
{
size_t v___x_1402_; size_t v___x_1403_; lean_object* v___x_1404_; 
v___x_1402_ = ((size_t)1ULL);
v___x_1403_ = lean_usize_add(v_i_1384_, v___x_1402_);
v___x_1404_ = lean_array_uset(v_bs_x27_1396_, v_i_1384_, v___y_1400_);
v_i_1384_ = v___x_1403_;
v_bs_1385_ = v___x_1404_;
goto _start;
}
else
{
uint8_t v_tag_1407_; 
lean_dec_ref(v_bs_x27_1396_);
v_tag_1407_ = 1;
struct lean_results_1 _res = {v___y_1400_, v_tag_1407_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___redArg___boxed(lean_object* v_a_1408_, lean_object* v_funTypes_1409_, lean_object* v_sz_1410_, lean_object* v_i_1411_, lean_object* v_bs_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
size_t v_sz_boxed_1418_; size_t v_i_boxed_1419_; lean_object* v_res_1420_; 
v_sz_boxed_1418_ = lean_unbox_usize(v_sz_1410_);
lean_dec(v_sz_1410_);
v_i_boxed_1419_ = lean_unbox_usize(v_i_1411_);
lean_dec(v_i_1411_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___redArg(v_a_1408_, v_funTypes_1409_, v_sz_boxed_1418_, v_i_boxed_1419_, v_bs_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
v_res_1420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1420_, 0, _res.v0);
}
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec_ref(v_funTypes_1409_);
lean_dec_ref(v_a_1408_);
return v_res_1420_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__3(lean_object* v_recArgInfos_1421_, lean_object* v_a_1422_, size_t v___x_1423_, lean_object* v___f_1424_, lean_object* v_funTypes_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
size_t v_sz_1431_; lean_object* v___y_1432_; uint8_t v___y_1433_; 
v_sz_1431_ = lean_array_size(v_recArgInfos_1421_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___redArg(v_a_1422_, v_funTypes_1425_, v_sz_1431_, v___x_1423_, v_recArgInfos_1421_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v___y_1432_ = _res.v0;
v___y_1433_ = _res.v1;
}
if (v___y_1433_ == 0)
{
lean_object* v___x_1434_; 
lean_inc(v___y_1429_);
lean_inc_ref(v___y_1428_);
lean_inc(v___y_1427_);
lean_inc_ref(v___y_1426_);
v___x_1434_ = lean_apply_7(v___f_1424_, v_funTypes_1425_, v___y_1432_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1434_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1434_);
lean_dec_ref(v___x_1434_);
return _res;
}
else
{
uint8_t v_tag_1435_; 
lean_dec_ref(v_funTypes_1425_);
lean_dec_ref(v___f_1424_);
v_tag_1435_ = 1;
struct lean_results_1 _res = {v___y_1432_, v_tag_1435_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__3___boxed(lean_object* v_recArgInfos_1436_, lean_object* v_a_1437_, lean_object* v___x_1438_, lean_object* v___f_1439_, lean_object* v_funTypes_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_){
_start:
{
size_t v___x_26140__boxed_1446_; lean_object* v_res_1447_; 
v___x_26140__boxed_1446_ = lean_unbox_usize(v___x_1438_);
lean_dec(v___x_1438_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__3(v_recArgInfos_1436_, v_a_1437_, v___x_26140__boxed_1446_, v___f_1439_, v_funTypes_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
v_res_1447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1447_, 0, _res.v0);
}
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
lean_dec_ref(v_a_1437_);
return v_res_1447_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__0(lean_object* v_a_1448_, lean_object* v_a_1449_){
_start:
{
if (!lean_is_scalar(v_a_1448_))
{
lean_object* v_head_1451_; lean_object* v_tail_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1463_; 
v_head_1451_ = lean_ctor_get(v_a_1448_, 0);
v_tail_1452_ = lean_ctor_get(v_a_1448_, 1);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_a_1448_);
if (v_isSharedCheck_1463_ == 0)
{
v___x_1454_ = v_a_1448_;
v_isShared_1455_ = v_isSharedCheck_1463_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_tail_1452_);
lean_inc(v_head_1451_);
lean_dec(v_a_1448_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1463_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1460_; 
v___x_1456_ = l_Nat_reprFast(v_head_1451_);
lean_dec(v_head_1451_);
v___x_1457_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1457_, 0, v___x_1456_);
v___x_1458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
if (v_isShared_1455_ == 0)
{
lean_ctor_set(v___x_1454_, 1, v_a_1449_);
lean_ctor_set(v___x_1454_, 0, v___x_1458_);
v___x_1460_ = v___x_1454_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1462_; 
v_reuseFailAlloc_1462_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1462_, 0, v___x_1458_);
lean_ctor_set(v_reuseFailAlloc_1462_, 1, v_a_1449_);
v___x_1460_ = v_reuseFailAlloc_1462_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
v_a_1448_ = v_tail_1452_;
v_a_1449_ = v___x_1460_;
goto _start;
}
}
}
else
{
lean_object* v___x_1450_; 
v___x_1450_ = l_List_reverse___redArg(v_a_1449_);
return v___x_1450_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__23(lean_object* v_a_1464_, lean_object* v_a_1465_){
_start:
{
if (!lean_is_scalar(v_a_1464_))
{
lean_object* v_head_1467_; lean_object* v_tail_1468_; lean_object* v___x_1470_; uint8_t v_isShared_1471_; uint8_t v_isSharedCheck_1480_; 
v_head_1467_ = lean_ctor_get(v_a_1464_, 0);
v_tail_1468_ = lean_ctor_get(v_a_1464_, 1);
v_isSharedCheck_1480_ = !lean_is_exclusive(v_a_1464_);
if (v_isSharedCheck_1480_ == 0)
{
v___x_1470_ = v_a_1464_;
v_isShared_1471_ = v_isSharedCheck_1480_;
goto v_resetjp_1469_;
}
else
{
lean_inc(v_tail_1468_);
lean_inc(v_head_1467_);
lean_dec(v_a_1464_);
v___x_1470_ = lean_box(0);
v_isShared_1471_ = v_isSharedCheck_1480_;
goto v_resetjp_1469_;
}
v_resetjp_1469_:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1477_; 
v___x_1472_ = lean_array_to_list(v_head_1467_);
v___x_1473_ = lean_box(0);
v___x_1474_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__0(v___x_1472_, v___x_1473_);
v___x_1475_ = l_Lean_MessageData_ofList(v___x_1474_);
if (v_isShared_1471_ == 0)
{
lean_ctor_set(v___x_1470_, 1, v_a_1465_);
lean_ctor_set(v___x_1470_, 0, v___x_1475_);
v___x_1477_ = v___x_1470_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v___x_1475_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v_a_1465_);
v___x_1477_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
v_a_1464_ = v_tail_1468_;
v_a_1465_ = v___x_1477_;
goto _start;
}
}
}
else
{
lean_object* v___x_1466_; 
v___x_1466_ = l_List_reverse___redArg(v_a_1465_);
return v___x_1466_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg(lean_object* v_msg_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_){
_start:
{
lean_object* v_ref_1487_; lean_object* v___y_1488_; uint8_t v___y_1489_; lean_object* v___x_1490_; uint8_t v_tag_1491_; 
v_ref_1487_ = lean_ctor_get(v___y_1484_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11_spec__21(v_msg_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_);
v___y_1488_ = _res.v0;
v___y_1489_ = _res.v1;
}
lean_inc(v_ref_1487_);
v___x_1490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1490_, 0, v_ref_1487_);
lean_ctor_set(v___x_1490_, 1, v___y_1488_);
v_tag_1491_ = 1;
struct lean_results_1 _res = {v___x_1490_, v_tag_1491_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg___boxed(lean_object* v_msg_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v_res_1498_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg(v_msg_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
v_res_1498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1498_, 0, _res.v0);
}
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
return v_res_1498_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1500_; lean_object* v___x_1501_; 
v___x_1500_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__0));
v___x_1501_ = l_Lean_stringToMessageData(v___x_1500_);
return v___x_1501_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1503_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__2));
v___x_1504_ = l_Lean_stringToMessageData(v___x_1503_);
return v___x_1504_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4(lean_object* v_constName_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v___x_1511_; lean_object* v_env_1512_; lean_object* v___x_1513_; 
v___x_1511_ = lean_st_ref_get(v___y_1509_);
v_env_1512_ = lean_ctor_get(v___x_1511_, 0);
lean_inc_ref(v_env_1512_);
lean_dec(v___x_1511_);
v___x_1513_ = l_Lean_isInductiveCore_x3f(v_env_1512_, v_constName_1505_);
lean_dec_ref(v_env_1512_);
if (!lean_is_scalar(v___x_1513_))
{
lean_object* v_val_1522_; uint8_t v_tag_1523_; 
lean_dec(v_constName_1505_);
v_val_1522_ = lean_ctor_get(v___x_1513_, 0);
lean_inc(v_val_1522_);
lean_dec_ref_known(v___x_1513_, 1);
v_tag_1523_ = 0;
struct lean_results_1 _res = {v_val_1522_, v_tag_1523_};
return _res;
}
else
{
lean_object* v___x_1514_; uint8_t v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1514_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__1, &l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__1);
v___x_1515_ = 0;
v___x_1516_ = l_Lean_MessageData_ofConstName(v_constName_1505_, v___x_1515_);
v___x_1517_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1517_, 0, v___x_1514_);
lean_ctor_set(v___x_1517_, 1, v___x_1516_);
v___x_1518_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__3, &l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___closed__3);
v___x_1519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1517_);
lean_ctor_set(v___x_1519_, 1, v___x_1518_);
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg(v___x_1519_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4___boxed(lean_object* v_constName_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_){
_start:
{
lean_object* v_res_1530_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4(v_constName_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
v_res_1530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1530_, 0, _res.v0);
}
lean_dec(v___y_1528_);
lean_dec_ref(v___y_1527_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
return v_res_1530_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___redArg(lean_object* v_fixedParamPerms_1531_, lean_object* v_xs_1532_, size_t v_sz_1533_, size_t v_i_1534_, lean_object* v_bs_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_){
_start:
{
uint8_t v___x_1541_; 
v___x_1541_ = lean_usize_dec_lt(v_i_1534_, v_sz_1533_);
if (v___x_1541_ == 0)
{
uint8_t v_tag_1542_; 
lean_dec_ref(v_xs_1532_);
v_tag_1542_ = 0;
struct lean_results_1 _res = {v_bs_1535_, v_tag_1542_};
return _res;
}
else
{
lean_object* v_v_1543_; lean_object* v_perms_1544_; lean_object* v_type_1545_; lean_object* v___x_1546_; lean_object* v_bs_x27_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___y_1551_; uint8_t v___y_1552_; 
v_v_1543_ = lean_array_uget_borrowed(v_bs_1535_, v_i_1534_);
v_perms_1544_ = lean_ctor_get(v_fixedParamPerms_1531_, 1);
v_type_1545_ = lean_ctor_get(v_v_1543_, 6);
lean_inc_ref(v_type_1545_);
v___x_1546_ = lean_unsigned_to_nat(0u);
v_bs_x27_1547_ = lean_array_uset(v_bs_1535_, v_i_1534_, v___x_1546_);
v___x_1548_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0);
v___x_1549_ = lean_usize_to_nat(v_i_1534_);
v___x_1550_ = lean_array_get_borrowed(v___x_1548_, v_perms_1544_, v___x_1549_);
lean_dec(v___x_1549_);
lean_inc_ref(v_xs_1532_);
lean_inc(v___x_1550_);
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateForall(v___x_1550_, v_type_1545_, v_xs_1532_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
v___y_1551_ = _res.v0;
v___y_1552_ = _res.v1;
}
if (v___y_1552_ == 0)
{
size_t v___x_1553_; size_t v___x_1554_; lean_object* v___x_1555_; 
v___x_1553_ = ((size_t)1ULL);
v___x_1554_ = lean_usize_add(v_i_1534_, v___x_1553_);
v___x_1555_ = lean_array_uset(v_bs_x27_1547_, v_i_1534_, v___y_1551_);
v_i_1534_ = v___x_1554_;
v_bs_1535_ = v___x_1555_;
goto _start;
}
else
{
uint8_t v_tag_1558_; 
lean_dec_ref(v_bs_x27_1547_);
lean_dec_ref(v_xs_1532_);
v_tag_1558_ = 1;
struct lean_results_1 _res = {v___y_1551_, v_tag_1558_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___redArg___boxed(lean_object* v_fixedParamPerms_1559_, lean_object* v_xs_1560_, lean_object* v_sz_1561_, lean_object* v_i_1562_, lean_object* v_bs_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_){
_start:
{
size_t v_sz_boxed_1569_; size_t v_i_boxed_1570_; lean_object* v_res_1571_; 
v_sz_boxed_1569_ = lean_unbox_usize(v_sz_1561_);
lean_dec(v_sz_1561_);
v_i_boxed_1570_ = lean_unbox_usize(v_i_1562_);
lean_dec(v_i_1562_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___redArg(v_fixedParamPerms_1559_, v_xs_1560_, v_sz_boxed_1569_, v_i_boxed_1570_, v_bs_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_);
v_res_1571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1571_, 0, _res.v0);
}
lean_dec(v___y_1567_);
lean_dec_ref(v___y_1566_);
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
lean_dec_ref(v_fixedParamPerms_1559_);
return v_res_1571_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___redArg(lean_object* v_fixedParamPerms_1572_, lean_object* v_xs_1573_, size_t v_sz_1574_, size_t v_i_1575_, lean_object* v_bs_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
uint8_t v___x_1582_; 
v___x_1582_ = lean_usize_dec_lt(v_i_1575_, v_sz_1574_);
if (v___x_1582_ == 0)
{
uint8_t v_tag_1583_; 
lean_dec_ref(v_xs_1573_);
v_tag_1583_ = 0;
struct lean_results_1 _res = {v_bs_1576_, v_tag_1583_};
return _res;
}
else
{
lean_object* v_v_1584_; lean_object* v_perms_1585_; lean_object* v_value_1586_; lean_object* v___x_1587_; lean_object* v_bs_x27_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___y_1592_; uint8_t v___y_1593_; 
v_v_1584_ = lean_array_uget_borrowed(v_bs_1576_, v_i_1575_);
v_perms_1585_ = lean_ctor_get(v_fixedParamPerms_1572_, 1);
v_value_1586_ = lean_ctor_get(v_v_1584_, 7);
lean_inc_ref(v_value_1586_);
v___x_1587_ = lean_unsigned_to_nat(0u);
v_bs_x27_1588_ = lean_array_uset(v_bs_1576_, v_i_1575_, v___x_1587_);
v___x_1589_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0);
v___x_1590_ = lean_usize_to_nat(v_i_1575_);
v___x_1591_ = lean_array_get_borrowed(v___x_1589_, v_perms_1585_, v___x_1590_);
lean_dec(v___x_1590_);
lean_inc_ref(v_xs_1573_);
lean_inc(v___x_1591_);
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateLambda(v___x_1591_, v_value_1586_, v_xs_1573_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_);
v___y_1592_ = _res.v0;
v___y_1593_ = _res.v1;
}
if (v___y_1593_ == 0)
{
size_t v___x_1594_; size_t v___x_1595_; lean_object* v___x_1596_; 
v___x_1594_ = ((size_t)1ULL);
v___x_1595_ = lean_usize_add(v_i_1575_, v___x_1594_);
v___x_1596_ = lean_array_uset(v_bs_x27_1588_, v_i_1575_, v___y_1592_);
v_i_1575_ = v___x_1595_;
v_bs_1576_ = v___x_1596_;
goto _start;
}
else
{
uint8_t v_tag_1599_; 
lean_dec_ref(v_bs_x27_1588_);
lean_dec_ref(v_xs_1573_);
v_tag_1599_ = 1;
struct lean_results_1 _res = {v___y_1592_, v_tag_1599_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___redArg___boxed(lean_object* v_fixedParamPerms_1600_, lean_object* v_xs_1601_, lean_object* v_sz_1602_, lean_object* v_i_1603_, lean_object* v_bs_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_){
_start:
{
size_t v_sz_boxed_1610_; size_t v_i_boxed_1611_; lean_object* v_res_1612_; 
v_sz_boxed_1610_ = lean_unbox_usize(v_sz_1602_);
lean_dec(v_sz_1602_);
v_i_boxed_1611_ = lean_unbox_usize(v_i_1603_);
lean_dec(v_i_1603_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___redArg(v_fixedParamPerms_1600_, v_xs_1601_, v_sz_boxed_1610_, v_i_boxed_1611_, v_bs_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_);
v_res_1612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1612_, 0, _res.v0);
}
lean_dec(v___y_1608_);
lean_dec_ref(v___y_1607_);
lean_dec(v___y_1606_);
lean_dec_ref(v___y_1605_);
lean_dec_ref(v_fixedParamPerms_1600_);
return v_res_1612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__6(lean_object* v_xs_1613_, lean_object* v_f_1614_, lean_object* v_x_1615_, lean_object* v_as_1616_, size_t v_i_1617_, size_t v_stop_1618_, lean_object* v_b_1619_){
_start:
{
lean_object* v___y_1621_; uint8_t v___x_1625_; 
v___x_1625_ = lean_usize_dec_eq(v_i_1617_, v_stop_1618_);
if (v___x_1625_ == 0)
{
lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; uint8_t v___x_1630_; 
v___x_1626_ = l_Lean_Elab_Structural_instInhabitedRecArgInfo_default;
v___x_1627_ = lean_array_uget_borrowed(v_as_1616_, v_i_1617_);
v___x_1628_ = lean_array_get_borrowed(v___x_1626_, v_xs_1613_, v___x_1627_);
lean_inc_ref(v_f_1614_);
lean_inc(v___x_1628_);
v___x_1629_ = lean_apply_1(v_f_1614_, v___x_1628_);
v___x_1630_ = lean_nat_dec_eq(v___x_1629_, v_x_1615_);
lean_dec(v___x_1629_);
if (v___x_1630_ == 0)
{
v___y_1621_ = v_b_1619_;
goto v___jp_1620_;
}
else
{
lean_object* v___x_1631_; 
lean_inc(v___x_1627_);
v___x_1631_ = lean_array_push(v_b_1619_, v___x_1627_);
v___y_1621_ = v___x_1631_;
goto v___jp_1620_;
}
}
else
{
lean_dec_ref(v_f_1614_);
return v_b_1619_;
}
v___jp_1620_:
{
size_t v___x_1622_; size_t v___x_1623_; 
v___x_1622_ = ((size_t)1ULL);
v___x_1623_ = lean_usize_add(v_i_1617_, v___x_1622_);
v_i_1617_ = v___x_1623_;
v_b_1619_ = v___y_1621_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__6___boxed(lean_object* v_xs_1632_, lean_object* v_f_1633_, lean_object* v_x_1634_, lean_object* v_as_1635_, lean_object* v_i_1636_, lean_object* v_stop_1637_, lean_object* v_b_1638_){
_start:
{
size_t v_i_boxed_1639_; size_t v_stop_boxed_1640_; lean_object* v_res_1641_; 
v_i_boxed_1639_ = lean_unbox_usize(v_i_1636_);
lean_dec(v_i_1636_);
v_stop_boxed_1640_ = lean_unbox_usize(v_stop_1637_);
lean_dec(v_stop_1637_);
v_res_1641_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__6(v_xs_1632_, v_f_1633_, v_x_1634_, v_as_1635_, v_i_boxed_1639_, v_stop_boxed_1640_, v_b_1638_);
lean_dec_ref(v_as_1635_);
lean_dec(v_x_1634_);
lean_dec_ref(v_xs_1632_);
return v_res_1641_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8(lean_object* v_xs_1644_, lean_object* v_f_1645_, size_t v_sz_1646_, size_t v_i_1647_, lean_object* v_bs_1648_){
_start:
{
uint8_t v___x_1649_; 
v___x_1649_ = lean_usize_dec_lt(v_i_1647_, v_sz_1646_);
if (v___x_1649_ == 0)
{
lean_dec_ref(v_f_1645_);
return v_bs_1648_;
}
else
{
lean_object* v_v_1650_; lean_object* v___x_1651_; lean_object* v_bs_x27_1652_; lean_object* v___y_1654_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; uint8_t v___x_1663_; 
v_v_1650_ = lean_array_uget(v_bs_1648_, v_i_1647_);
v___x_1651_ = lean_unsigned_to_nat(0u);
v_bs_x27_1652_ = lean_array_uset(v_bs_1648_, v_i_1647_, v___x_1651_);
v___x_1659_ = lean_array_get_size(v_xs_1644_);
v___x_1660_ = l_Array_range(v___x_1659_);
v___x_1661_ = lean_array_get_size(v___x_1660_);
v___x_1662_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8___closed__0));
v___x_1663_ = lean_nat_dec_lt(v___x_1651_, v___x_1661_);
if (v___x_1663_ == 0)
{
lean_dec_ref(v___x_1660_);
lean_dec(v_v_1650_);
v___y_1654_ = v___x_1662_;
goto v___jp_1653_;
}
else
{
size_t v___x_1664_; size_t v___x_1665_; lean_object* v___x_1666_; 
v___x_1664_ = ((size_t)0ULL);
v___x_1665_ = lean_usize_of_nat(v___x_1661_);
lean_inc_ref(v_f_1645_);
v___x_1666_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__6(v_xs_1644_, v_f_1645_, v_v_1650_, v___x_1660_, v___x_1664_, v___x_1665_, v___x_1662_);
lean_dec_ref(v___x_1660_);
lean_dec(v_v_1650_);
v___y_1654_ = v___x_1666_;
goto v___jp_1653_;
}
v___jp_1653_:
{
size_t v___x_1655_; size_t v___x_1656_; lean_object* v___x_1657_; 
v___x_1655_ = ((size_t)1ULL);
v___x_1656_ = lean_usize_add(v_i_1647_, v___x_1655_);
v___x_1657_ = lean_array_uset(v_bs_x27_1652_, v_i_1647_, v___y_1654_);
v_i_1647_ = v___x_1656_;
v_bs_1648_ = v___x_1657_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8___boxed(lean_object* v_xs_1667_, lean_object* v_f_1668_, lean_object* v_sz_1669_, lean_object* v_i_1670_, lean_object* v_bs_1671_){
_start:
{
size_t v_sz_boxed_1672_; size_t v_i_boxed_1673_; lean_object* v_res_1674_; 
v_sz_boxed_1672_ = lean_unbox_usize(v_sz_1669_);
lean_dec(v_sz_1669_);
v_i_boxed_1673_ = lean_unbox_usize(v_i_1670_);
lean_dec(v_i_1670_);
v_res_1674_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8(v_xs_1667_, v_f_1668_, v_sz_boxed_1672_, v_i_boxed_1673_, v_bs_1671_);
lean_dec_ref(v_xs_1667_);
return v_res_1674_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__11(lean_object* v_as_1675_, size_t v_i_1676_, size_t v_stop_1677_, lean_object* v_b_1678_){
_start:
{
uint8_t v___x_1679_; 
v___x_1679_ = lean_usize_dec_eq(v_i_1676_, v_stop_1677_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; lean_object* v___x_1681_; size_t v___x_1682_; size_t v___x_1683_; 
v___x_1680_ = lean_array_uget_borrowed(v_as_1675_, v_i_1676_);
v___x_1681_ = l_Array_append___redArg(v_b_1678_, v___x_1680_);
v___x_1682_ = ((size_t)1ULL);
v___x_1683_ = lean_usize_add(v_i_1676_, v___x_1682_);
v_i_1676_ = v___x_1683_;
v_b_1678_ = v___x_1681_;
goto _start;
}
else
{
return v_b_1678_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__11___boxed(lean_object* v_as_1685_, lean_object* v_i_1686_, lean_object* v_stop_1687_, lean_object* v_b_1688_){
_start:
{
size_t v_i_boxed_1689_; size_t v_stop_boxed_1690_; lean_object* v_res_1691_; 
v_i_boxed_1689_ = lean_unbox_usize(v_i_1686_);
lean_dec(v_i_1686_);
v_stop_boxed_1690_ = lean_unbox_usize(v_stop_1687_);
lean_dec(v_stop_1687_);
v_res_1691_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__11(v_as_1685_, v_i_boxed_1689_, v_stop_boxed_1690_, v_b_1688_);
lean_dec_ref(v_as_1685_);
return v_res_1691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___redArg(lean_object* v_as_1692_, size_t v_lo_1693_, size_t v_hi_1694_, size_t v_i_1695_, size_t v_k_1696_){
_start:
{
lean_object* v___y_1698_; uint8_t v___x_1710_; 
v___x_1710_ = lean_usize_dec_lt(v_k_1696_, v_hi_1694_);
if (v___x_1710_ == 0)
{
uint8_t v___x_1711_; 
v___x_1711_ = lean_usize_dec_eq(v_lo_1693_, v_hi_1694_);
if (v___x_1711_ == 0)
{
lean_object* v_as_1712_; uint8_t v___x_1713_; 
v_as_1712_ = lean_array_uswap(v_as_1692_, v_i_1695_, v_hi_1694_);
v___x_1713_ = lean_usize_dec_le(v_hi_1694_, v_i_1695_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; size_t v___x_1715_; size_t v___x_1716_; 
v___x_1714_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___redArg(v_as_1712_, v_lo_1693_, v_i_1695_, v_lo_1693_, v_lo_1693_);
v___x_1715_ = ((size_t)1ULL);
v___x_1716_ = lean_usize_add(v_i_1695_, v___x_1715_);
v_as_1692_ = v___x_1714_;
v_lo_1693_ = v___x_1716_;
v_i_1695_ = v___x_1716_;
v_k_1696_ = v___x_1716_;
goto _start;
}
else
{
return v_as_1712_;
}
}
else
{
return v_as_1692_;
}
}
else
{
uint8_t v___x_1718_; 
v___x_1718_ = lean_usize_dec_eq(v_k_1696_, v_lo_1693_);
if (v___x_1718_ == 0)
{
v___y_1698_ = v_as_1692_;
goto v___jp_1697_;
}
else
{
size_t v___x_1719_; size_t v___x_1720_; size_t v___x_1721_; size_t v_mid_1722_; lean_object* v___y_1724_; lean_object* v___y_1730_; lean_object* v___x_1735_; lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1719_ = lean_usize_sub(v_hi_1694_, v_lo_1693_);
v___x_1720_ = ((size_t)1ULL);
v___x_1721_ = lean_usize_shift_right(v___x_1719_, v___x_1720_);
v_mid_1722_ = lean_usize_add(v_lo_1693_, v___x_1721_);
v___x_1735_ = lean_array_uget_borrowed(v_as_1692_, v_mid_1722_);
v___x_1736_ = lean_array_uget_borrowed(v_as_1692_, v_lo_1693_);
v___x_1737_ = lean_nat_dec_lt(v___x_1735_, v___x_1736_);
if (v___x_1737_ == 0)
{
v___y_1730_ = v_as_1692_;
goto v___jp_1729_;
}
else
{
lean_object* v___x_1738_; 
v___x_1738_ = lean_array_uswap(v_as_1692_, v_lo_1693_, v_mid_1722_);
v___y_1730_ = v___x_1738_;
goto v___jp_1729_;
}
v___jp_1723_:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; uint8_t v___x_1727_; 
v___x_1725_ = lean_array_uget_borrowed(v___y_1724_, v_mid_1722_);
v___x_1726_ = lean_array_uget_borrowed(v___y_1724_, v_hi_1694_);
v___x_1727_ = lean_nat_dec_lt(v___x_1725_, v___x_1726_);
if (v___x_1727_ == 0)
{
v___y_1698_ = v___y_1724_;
goto v___jp_1697_;
}
else
{
lean_object* v___x_1728_; 
v___x_1728_ = lean_array_uswap(v___y_1724_, v_mid_1722_, v_hi_1694_);
v___y_1698_ = v___x_1728_;
goto v___jp_1697_;
}
}
v___jp_1729_:
{
lean_object* v___x_1731_; lean_object* v___x_1732_; uint8_t v___x_1733_; 
v___x_1731_ = lean_array_uget_borrowed(v___y_1730_, v_hi_1694_);
v___x_1732_ = lean_array_uget_borrowed(v___y_1730_, v_lo_1693_);
v___x_1733_ = lean_nat_dec_lt(v___x_1731_, v___x_1732_);
if (v___x_1733_ == 0)
{
v___y_1724_ = v___y_1730_;
goto v___jp_1723_;
}
else
{
lean_object* v___x_1734_; 
v___x_1734_ = lean_array_uswap(v___y_1730_, v_lo_1693_, v_hi_1694_);
v___y_1724_ = v___x_1734_;
goto v___jp_1723_;
}
}
}
}
v___jp_1697_:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1699_ = lean_array_uget_borrowed(v___y_1698_, v_k_1696_);
v___x_1700_ = lean_array_uget_borrowed(v___y_1698_, v_hi_1694_);
v___x_1701_ = lean_nat_dec_lt(v___x_1699_, v___x_1700_);
if (v___x_1701_ == 0)
{
size_t v___x_1702_; size_t v___x_1703_; 
v___x_1702_ = ((size_t)1ULL);
v___x_1703_ = lean_usize_add(v_k_1696_, v___x_1702_);
v_as_1692_ = v___y_1698_;
v_k_1696_ = v___x_1703_;
goto _start;
}
else
{
lean_object* v___x_1705_; size_t v___x_1706_; size_t v___x_1707_; size_t v___x_1708_; 
v___x_1705_ = lean_array_uswap(v___y_1698_, v_i_1695_, v_k_1696_);
v___x_1706_ = ((size_t)1ULL);
v___x_1707_ = lean_usize_add(v_i_1695_, v___x_1706_);
v___x_1708_ = lean_usize_add(v_k_1696_, v___x_1706_);
v_as_1692_ = v___x_1705_;
v_i_1695_ = v___x_1707_;
v_k_1696_ = v___x_1708_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___redArg___boxed(lean_object* v_as_1739_, lean_object* v_lo_1740_, lean_object* v_hi_1741_, lean_object* v_i_1742_, lean_object* v_k_1743_){
_start:
{
size_t v_lo_boxed_1744_; size_t v_hi_boxed_1745_; size_t v_i_boxed_1746_; size_t v_k_boxed_1747_; lean_object* v_res_1748_; 
v_lo_boxed_1744_ = lean_unbox_usize(v_lo_1740_);
lean_dec(v_lo_1740_);
v_hi_boxed_1745_ = lean_unbox_usize(v_hi_1741_);
lean_dec(v_hi_1741_);
v_i_boxed_1746_ = lean_unbox_usize(v_i_1742_);
lean_dec(v_i_1742_);
v_k_boxed_1747_ = lean_unbox_usize(v_k_1743_);
lean_dec(v_k_1743_);
v_res_1748_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___redArg(v_as_1739_, v_lo_boxed_1744_, v_hi_boxed_1745_, v_i_boxed_1746_, v_k_boxed_1747_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__7(lean_object* v_msg_1749_){
_start:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1750_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0);
v___x_1751_ = lean_panic_fn_borrowed(v___x_1750_, v_msg_1749_);
return v___x_1751_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___redArg(lean_object* v_xs_1752_, lean_object* v_ys_1753_, lean_object* v_x_1754_){
_start:
{
lean_object* v_zero_1755_; uint8_t v_isZero_1756_; 
v_zero_1755_ = lean_unsigned_to_nat(0u);
v_isZero_1756_ = lean_nat_dec_eq(v_x_1754_, v_zero_1755_);
if (v_isZero_1756_ == 1)
{
lean_dec(v_x_1754_);
return v_isZero_1756_;
}
else
{
lean_object* v_one_1757_; lean_object* v_n_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; uint8_t v___x_1761_; 
v_one_1757_ = lean_unsigned_to_nat(1u);
v_n_1758_ = lean_nat_sub(v_x_1754_, v_one_1757_);
lean_dec(v_x_1754_);
v___x_1759_ = lean_array_fget_borrowed(v_xs_1752_, v_n_1758_);
v___x_1760_ = lean_array_fget_borrowed(v_ys_1753_, v_n_1758_);
v___x_1761_ = lean_nat_dec_eq(v___x_1759_, v___x_1760_);
if (v___x_1761_ == 0)
{
lean_dec(v_n_1758_);
return v___x_1761_;
}
else
{
v_x_1754_ = v_n_1758_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___redArg___boxed(lean_object* v_xs_1763_, lean_object* v_ys_1764_, lean_object* v_x_1765_){
_start:
{
uint8_t v_res_1766_; lean_object* v_r_1767_; 
v_res_1766_ = l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___redArg(v_xs_1763_, v_ys_1764_, v_x_1765_);
lean_dec_ref(v_ys_1764_);
lean_dec_ref(v_xs_1763_);
v_r_1767_ = lean_box(v_res_1766_);
return v_r_1767_;
}
}
static lean_object* _init_l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__2(void){
_start:
{
lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1770_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__1));
v___x_1771_ = lean_unsigned_to_nat(2u);
v___x_1772_ = lean_unsigned_to_nat(63u);
v___x_1773_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__0));
v___x_1774_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg___closed__0));
v___x_1775_ = l_mkPanicMessageWithDecl(v___x_1774_, v___x_1773_, v___x_1772_, v___x_1771_, v___x_1770_);
return v___x_1775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5(lean_object* v_f_1779_, lean_object* v_xs_1780_, lean_object* v_ys_1781_){
_start:
{
size_t v_sz_1785_; size_t v___x_1786_; lean_object* v_positions_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___y_1791_; lean_object* v___y_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v___y_1813_; lean_object* v___y_1814_; lean_object* v___y_1817_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; uint8_t v___x_1828_; 
v_sz_1785_ = lean_array_size(v_ys_1781_);
v___x_1786_ = ((size_t)0ULL);
v_positions_1787_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__8(v_xs_1780_, v_f_1779_, v_sz_1785_, v___x_1786_, v_ys_1781_);
v___x_1788_ = lean_array_get_size(v_xs_1780_);
v___x_1789_ = l_Array_range(v___x_1788_);
v___x_1825_ = lean_unsigned_to_nat(0u);
v___x_1826_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__4));
v___x_1827_ = lean_array_get_size(v_positions_1787_);
v___x_1828_ = lean_nat_dec_lt(v___x_1825_, v___x_1827_);
if (v___x_1828_ == 0)
{
v___y_1817_ = v___x_1826_;
goto v___jp_1816_;
}
else
{
size_t v___x_1829_; lean_object* v___x_1830_; 
v___x_1829_ = lean_usize_of_nat(v___x_1827_);
v___x_1830_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__11(v_positions_1787_, v___x_1786_, v___x_1829_, v___x_1826_);
v___y_1817_ = v___x_1830_;
goto v___jp_1816_;
}
v___jp_1782_:
{
lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1783_ = lean_obj_once(&l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__2, &l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__2_once, _init_l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__2);
v___x_1784_ = l_panic___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__7(v___x_1783_);
return v___x_1784_;
}
v___jp_1790_:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; uint8_t v___x_1794_; 
v___x_1792_ = lean_array_get_size(v___x_1789_);
v___x_1793_ = lean_array_get_size(v___y_1791_);
v___x_1794_ = lean_nat_dec_eq(v___x_1792_, v___x_1793_);
if (v___x_1794_ == 0)
{
lean_dec_ref(v___y_1791_);
lean_dec_ref(v___x_1789_);
lean_dec_ref(v_positions_1787_);
goto v___jp_1782_;
}
else
{
uint8_t v___x_1795_; 
v___x_1795_ = l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___redArg(v___x_1789_, v___y_1791_, v___x_1792_);
lean_dec_ref(v___y_1791_);
lean_dec_ref(v___x_1789_);
if (v___x_1795_ == 0)
{
lean_dec_ref(v_positions_1787_);
goto v___jp_1782_;
}
else
{
return v_positions_1787_;
}
}
}
v___jp_1796_:
{
size_t v___x_1802_; lean_object* v___x_1803_; uint8_t v___x_1804_; 
v___x_1802_ = lean_usize_of_nat(v___y_1798_);
v___x_1803_ = lean_usize_to_nat(v___x_1802_);
v___x_1804_ = lean_nat_dec_eq(v___x_1803_, v___y_1798_);
lean_dec(v___x_1803_);
if (v___x_1804_ == 0)
{
lean_object* v___x_1805_; 
lean_inc_ref(v___y_1800_);
v___x_1805_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___y_1800_, v___y_1798_, v___y_1797_, v___y_1799_, v___y_1801_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1801_);
lean_dec(v___y_1798_);
v___y_1791_ = v___x_1805_;
goto v___jp_1790_;
}
else
{
size_t v_lo_1806_; size_t v_hi_1807_; lean_object* v___x_1808_; 
lean_dec(v___y_1798_);
v_lo_1806_ = lean_usize_of_nat(v___y_1799_);
lean_dec(v___y_1799_);
v_hi_1807_ = lean_usize_of_nat(v___y_1801_);
lean_dec(v___y_1801_);
v___x_1808_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___redArg(v___y_1797_, v_lo_1806_, v_hi_1807_, v_lo_1806_, v_lo_1806_);
v___y_1791_ = v___x_1808_;
goto v___jp_1790_;
}
}
v___jp_1809_:
{
uint8_t v___x_1815_; 
v___x_1815_ = lean_nat_dec_le(v___y_1814_, v___y_1812_);
if (v___x_1815_ == 0)
{
lean_dec(v___y_1812_);
lean_inc(v___y_1814_);
v___y_1797_ = v___y_1811_;
v___y_1798_ = v___y_1810_;
v___y_1799_ = v___y_1814_;
v___y_1800_ = v___y_1813_;
v___y_1801_ = v___y_1814_;
goto v___jp_1796_;
}
else
{
v___y_1797_ = v___y_1811_;
v___y_1798_ = v___y_1810_;
v___y_1799_ = v___y_1814_;
v___y_1800_ = v___y_1813_;
v___y_1801_ = v___y_1812_;
goto v___jp_1796_;
}
}
v___jp_1816_:
{
lean_object* v___x_1818_; lean_object* v___x_1819_; uint8_t v___x_1820_; 
v___x_1818_ = lean_array_get_size(v___y_1817_);
v___x_1819_ = lean_unsigned_to_nat(0u);
v___x_1820_ = lean_nat_dec_eq(v___x_1818_, v___x_1819_);
if (v___x_1820_ == 0)
{
lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; uint8_t v___x_1824_; 
v___x_1821_ = ((lean_object*)(l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___closed__3));
v___x_1822_ = lean_unsigned_to_nat(1u);
v___x_1823_ = lean_nat_sub(v___x_1818_, v___x_1822_);
v___x_1824_ = lean_nat_dec_le(v___x_1819_, v___x_1823_);
if (v___x_1824_ == 0)
{
lean_inc(v___x_1823_);
v___y_1810_ = v___x_1818_;
v___y_1811_ = v___y_1817_;
v___y_1812_ = v___x_1823_;
v___y_1813_ = v___x_1821_;
v___y_1814_ = v___x_1823_;
goto v___jp_1809_;
}
else
{
v___y_1810_ = v___x_1818_;
v___y_1811_ = v___y_1817_;
v___y_1812_ = v___x_1823_;
v___y_1813_ = v___x_1821_;
v___y_1814_ = v___x_1819_;
goto v___jp_1809_;
}
}
else
{
v___y_1791_ = v___y_1817_;
goto v___jp_1790_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5___boxed(lean_object* v_f_1831_, lean_object* v_xs_1832_, lean_object* v_ys_1833_){
_start:
{
lean_object* v_res_1834_; 
v_res_1834_ = l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5(v_f_1831_, v_xs_1832_, v_ys_1833_);
lean_dec_ref(v_xs_1832_);
return v_res_1834_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___redArg(lean_object* v_a_1835_, lean_object* v_a_1836_, size_t v_sz_1837_, size_t v_i_1838_, lean_object* v_bs_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_){
_start:
{
uint8_t v___x_1845_; 
v___x_1845_ = lean_usize_dec_lt(v_i_1838_, v_sz_1837_);
if (v___x_1845_ == 0)
{
uint8_t v_tag_1846_; 
v_tag_1846_ = 0;
struct lean_results_1 _res = {v_bs_1839_, v_tag_1846_};
return _res;
}
else
{
lean_object* v___x_1847_; lean_object* v_v_1848_; lean_object* v___x_1849_; lean_object* v_bs_x27_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___y_1854_; uint8_t v___y_1855_; 
v___x_1847_ = l_Lean_instInhabitedExpr;
v_v_1848_ = lean_array_uget(v_bs_1839_, v_i_1838_);
v___x_1849_ = lean_unsigned_to_nat(0u);
v_bs_x27_1850_ = lean_array_uset(v_bs_1839_, v_i_1838_, v___x_1849_);
v___x_1851_ = lean_usize_to_nat(v_i_1838_);
v___x_1852_ = lean_array_get_borrowed(v___x_1847_, v_a_1835_, v___x_1851_);
v___x_1853_ = lean_array_get_borrowed(v___x_1847_, v_a_1836_, v___x_1851_);
lean_dec(v___x_1851_);
lean_inc(v___x_1853_);
lean_inc(v___x_1852_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_mkBRecOnMotive(v_v_1848_, v___x_1852_, v___x_1853_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_);
v___y_1854_ = _res.v0;
v___y_1855_ = _res.v1;
}
if (v___y_1855_ == 0)
{
size_t v___x_1856_; size_t v___x_1857_; lean_object* v___x_1858_; 
v___x_1856_ = ((size_t)1ULL);
v___x_1857_ = lean_usize_add(v_i_1838_, v___x_1856_);
v___x_1858_ = lean_array_uset(v_bs_x27_1850_, v_i_1838_, v___y_1854_);
v_i_1838_ = v___x_1857_;
v_bs_1839_ = v___x_1858_;
goto _start;
}
else
{
uint8_t v_tag_1861_; 
lean_dec_ref(v_bs_x27_1850_);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1854_, v_tag_1861_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___redArg___boxed(lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_sz_1864_, lean_object* v_i_1865_, lean_object* v_bs_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
size_t v_sz_boxed_1872_; size_t v_i_boxed_1873_; lean_object* v_res_1874_; 
v_sz_boxed_1872_ = lean_unbox_usize(v_sz_1864_);
lean_dec(v_sz_1864_);
v_i_boxed_1873_ = lean_unbox_usize(v_i_1865_);
lean_dec(v_i_1865_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___redArg(v_a_1862_, v_a_1863_, v_sz_boxed_1872_, v_i_boxed_1873_, v_bs_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v___y_1868_);
lean_dec_ref(v___y_1867_);
lean_dec_ref(v_a_1863_);
lean_dec_ref(v_a_1862_);
return v_res_1874_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__8(void){
_start:
{
lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1887_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__7));
v___x_1888_ = l_Lean_stringToMessageData(v___x_1887_);
return v___x_1888_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__10(void){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1890_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__9));
v___x_1891_ = l_Lean_stringToMessageData(v___x_1890_);
return v___x_1891_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion(lean_object* v_preDefs_1892_, lean_object* v_fixedParamPerms_1893_, lean_object* v_xs_1894_, lean_object* v_recArgInfos_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_){
_start:
{
lean_object* v___f_1901_; lean_object* v___f_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; size_t v_sz_1906_; size_t v___x_1907_; lean_object* v___y_1908_; uint8_t v___y_1909_; 
v___f_1901_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__0));
v___f_1902_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__1));
v___x_1903_ = lean_box(0);
v___x_1904_ = l_Lean_Elab_Structural_instInhabitedRecArgInfo_default;
v___x_1905_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v_sz_1906_ = lean_array_size(v_preDefs_1892_);
v___x_1907_ = ((size_t)0ULL);
lean_inc_ref(v_preDefs_1892_);
lean_inc_ref(v_xs_1894_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___redArg(v_fixedParamPerms_1893_, v_xs_1894_, v_sz_1906_, v___x_1907_, v_preDefs_1892_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
if (v___y_1909_ == 0)
{
lean_object* v___y_1910_; uint8_t v___y_1911_; 
lean_inc_ref(v_preDefs_1892_);
lean_inc_ref(v_xs_1894_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___redArg(v_fixedParamPerms_1893_, v_xs_1894_, v_sz_1906_, v___x_1907_, v_preDefs_1892_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
v___y_1910_ = _res.v0;
v___y_1911_ = _res.v1;
}
if (v___y_1911_ == 0)
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v_indGroupInst_1914_; lean_object* v_toIndGroupInfo_1915_; lean_object* v_all_1916_; lean_object* v___x_1918_; uint8_t v_isShared_1919_; uint8_t v_isSharedCheck_1975_; 
v___x_1912_ = lean_unsigned_to_nat(0u);
v___x_1913_ = lean_array_get_borrowed(v___x_1904_, v_recArgInfos_1895_, v___x_1912_);
v_indGroupInst_1914_ = lean_ctor_get(v___x_1913_, 4);
v_toIndGroupInfo_1915_ = lean_ctor_get(v_indGroupInst_1914_, 0);
lean_inc_ref(v_toIndGroupInfo_1915_);
v_all_1916_ = lean_ctor_get(v_toIndGroupInfo_1915_, 0);
v_isSharedCheck_1975_ = !lean_is_exclusive(v_toIndGroupInfo_1915_);
if (v_isSharedCheck_1975_ == 0)
{
lean_object* v_unused_1976_; 
v_unused_1976_ = lean_ctor_get(v_toIndGroupInfo_1915_, 1);
lean_dec(v_unused_1976_);
v___x_1918_ = v_toIndGroupInfo_1915_;
v_isShared_1919_ = v_isSharedCheck_1975_;
goto v_resetjp_1917_;
}
else
{
lean_inc(v_all_1916_);
lean_dec(v_toIndGroupInfo_1915_);
v___x_1918_ = lean_box(0);
v_isShared_1919_ = v_isSharedCheck_1975_;
goto v_resetjp_1917_;
}
v_resetjp_1917_:
{
lean_object* v___x_1920_; lean_object* v___y_1921_; uint8_t v___y_1922_; 
v___x_1920_ = lean_array_get(v___x_1903_, v_all_1916_, v___x_1912_);
lean_dec_ref(v_all_1916_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4(v___x_1920_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
v___y_1921_ = _res.v0;
v___y_1922_ = _res.v1;
}
if (v___y_1922_ == 0)
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___f_1927_; lean_object* v___y_1929_; lean_object* v___y_1930_; lean_object* v___y_1931_; lean_object* v___y_1932_; lean_object* v___y_1954_; uint8_t v___y_1955_; uint8_t v___x_1956_; 
v___x_1923_ = l_Lean_InductiveVal_numTypeFormers(v___y_1921_);
v___x_1924_ = l_Array_range(v___x_1923_);
v___x_1925_ = l_Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5(v___f_1902_, v_recArgInfos_1895_, v___x_1924_);
v___x_1926_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5));
v___f_1927_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__6));
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1(v___x_1926_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
v___y_1954_ = _res.v0;
v___y_1955_ = _res.v1;
}
v___x_1956_ = lean_unbox(v___y_1954_);
lean_dec(v___y_1954_);
if (v___x_1956_ == 0)
{
lean_del_object(v___x_1918_);
v___y_1929_ = v_a_1896_;
v___y_1930_ = v_a_1897_;
v___y_1931_ = v_a_1898_;
v___y_1932_ = v_a_1899_;
goto v___jp_1928_;
}
else
{
lean_object* v_toConstantVal_1957_; lean_object* v_name_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1962_; 
v_toConstantVal_1957_ = lean_ctor_get(v___y_1921_, 0);
v_name_1958_ = lean_ctor_get(v_toConstantVal_1957_, 0);
v___x_1959_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__8);
lean_inc(v_name_1958_);
v___x_1960_ = l_Lean_MessageData_ofName(v_name_1958_);
if (v_isShared_1919_ == 0)
{
lean_ctor_set_tag(v___x_1918_, 8);
lean_ctor_set(v___x_1918_, 1, v___x_1960_);
lean_ctor_set(v___x_1918_, 0, v___x_1959_);
v___x_1962_ = v___x_1918_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1973_; 
v_reuseFailAlloc_1973_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1973_, 0, v___x_1959_);
lean_ctor_set(v_reuseFailAlloc_1973_, 1, v___x_1960_);
v___x_1962_ = v_reuseFailAlloc_1973_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___y_1970_; uint8_t v___y_1971_; 
v___x_1963_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__10, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__10);
v___x_1964_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1962_);
lean_ctor_set(v___x_1964_, 1, v___x_1963_);
lean_inc_ref(v___x_1925_);
v___x_1965_ = lean_array_to_list(v___x_1925_);
v___x_1966_ = lean_box(0);
v___x_1967_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__23(v___x_1965_, v___x_1966_);
v___x_1968_ = l_Lean_MessageData_ofList(v___x_1967_);
v___x_1969_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1964_);
lean_ctor_set(v___x_1969_, 1, v___x_1968_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v___x_1926_, v___x_1969_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_);
v___y_1970_ = _res.v0;
v___y_1971_ = _res.v1;
}
if (v___y_1971_ == 0)
{
lean_dec(v___y_1970_);
v___y_1929_ = v_a_1896_;
v___y_1930_ = v_a_1897_;
v___y_1931_ = v_a_1898_;
v___y_1932_ = v_a_1899_;
goto v___jp_1928_;
}
else
{
uint8_t v_tag_1972_; 
lean_dec_ref(v___x_1925_);
lean_dec(v___y_1921_);
lean_dec(v___y_1910_);
lean_dec(v___y_1908_);
lean_dec_ref(v_recArgInfos_1895_);
lean_dec_ref(v_xs_1894_);
lean_dec_ref(v_fixedParamPerms_1893_);
lean_dec_ref(v_preDefs_1892_);
v_tag_1972_ = 1;
struct lean_results_1 _res = {v___y_1970_, v_tag_1972_};
return _res;
}
}
}
v___jp_1928_:
{
lean_object* v_toConstantVal_1933_; lean_object* v_numIndices_1934_; lean_object* v_name_1935_; lean_object* v___y_1936_; uint8_t v___y_1937_; 
v_toConstantVal_1933_ = lean_ctor_get(v___y_1921_, 0);
lean_inc_ref(v_toConstantVal_1933_);
v_numIndices_1934_ = lean_ctor_get(v___y_1921_, 2);
lean_inc(v_numIndices_1934_);
lean_dec(v___y_1921_);
v_name_1935_ = lean_ctor_get(v_toConstantVal_1933_, 0);
lean_inc(v_name_1935_);
lean_dec_ref(v_toConstantVal_1933_);
{
struct lean_results_1 _res = l_Lean_Meta_IndPredBelow_usesIndPredBelow(v_name_1935_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
v___y_1936_ = _res.v0;
v___y_1937_ = _res.v1;
}
if (v___y_1937_ == 0)
{
lean_object* v___x_1938_; lean_object* v___f_1939_; uint8_t v___x_1940_; 
v___x_1938_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed__const__1));
lean_inc(v___y_1936_);
lean_inc(v_numIndices_1934_);
lean_inc_ref(v_preDefs_1892_);
lean_inc_ref(v_xs_1894_);
lean_inc_ref(v_fixedParamPerms_1893_);
lean_inc_ref(v___x_1925_);
lean_inc(v___y_1908_);
lean_inc_ref(v_recArgInfos_1895_);
v___f_1939_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2___boxed), 21, 14);
lean_closure_set(v___f_1939_, 0, v_recArgInfos_1895_);
lean_closure_set(v___f_1939_, 1, v___y_1908_);
lean_closure_set(v___f_1939_, 2, v___x_1925_);
lean_closure_set(v___f_1939_, 3, v___x_1938_);
lean_closure_set(v___f_1939_, 4, v_fixedParamPerms_1893_);
lean_closure_set(v___f_1939_, 5, v_xs_1894_);
lean_closure_set(v___f_1939_, 6, v___x_1912_);
lean_closure_set(v___f_1939_, 7, v_preDefs_1892_);
lean_closure_set(v___f_1939_, 8, v_numIndices_1934_);
lean_closure_set(v___f_1939_, 9, v___f_1901_);
lean_closure_set(v___f_1939_, 10, v___x_1926_);
lean_closure_set(v___f_1939_, 11, v___y_1936_);
lean_closure_set(v___f_1939_, 12, v___x_1905_);
lean_closure_set(v___f_1939_, 13, v___f_1927_);
v___x_1940_ = lean_unbox(v___y_1936_);
if (v___x_1940_ == 0)
{
size_t v_sz_1941_; lean_object* v___y_1942_; uint8_t v___y_1943_; 
lean_dec_ref(v___f_1939_);
v_sz_1941_ = lean_array_size(v_recArgInfos_1895_);
lean_inc_ref(v_recArgInfos_1895_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___redArg(v___y_1908_, v___y_1910_, v_sz_1941_, v___x_1907_, v_recArgInfos_1895_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
v___y_1942_ = _res.v0;
v___y_1943_ = _res.v1;
}
lean_dec(v___y_1910_);
if (v___y_1943_ == 0)
{
lean_object* v___x_1944_; uint8_t v___x_1945_; lean_object* v___y_1946_; uint8_t v___y_1947_; 
v___x_1944_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg___closed__0));
v___x_1945_ = lean_unbox(v___y_1936_);
lean_dec(v___y_1936_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__2(v_recArgInfos_1895_, v___y_1908_, v___x_1925_, v___x_1907_, v_fixedParamPerms_1893_, v_xs_1894_, v___x_1912_, v_preDefs_1892_, v_numIndices_1934_, v___f_1901_, v___x_1926_, v___x_1945_, v___x_1905_, v___f_1927_, v___x_1944_, v___y_1942_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
v___y_1946_ = _res.v0;
v___y_1947_ = _res.v1;
}
lean_dec(v_numIndices_1934_);
lean_dec(v___y_1908_);
struct lean_results_1 _res = {v___y_1946_, v___y_1947_};
return _res;
}
else
{
uint8_t v_tag_1948_; 
lean_dec(v___y_1936_);
lean_dec(v_numIndices_1934_);
lean_dec_ref(v___x_1925_);
lean_dec(v___y_1908_);
lean_dec_ref(v_recArgInfos_1895_);
lean_dec_ref(v_xs_1894_);
lean_dec_ref(v_fixedParamPerms_1893_);
lean_dec_ref(v_preDefs_1892_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1942_, v_tag_1948_};
return _res;
}
}
else
{
lean_object* v___x_1949_; lean_object* v___f_1950_; 
lean_dec(v___y_1936_);
lean_dec(v_numIndices_1934_);
lean_dec_ref(v___x_1925_);
lean_dec(v___y_1910_);
lean_dec_ref(v_xs_1894_);
lean_dec_ref(v_fixedParamPerms_1893_);
lean_dec_ref(v_preDefs_1892_);
v___x_1949_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed__const__1));
lean_inc(v___y_1908_);
v___f_1950_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__3___boxed), 10, 4);
lean_closure_set(v___f_1950_, 0, v_recArgInfos_1895_);
lean_closure_set(v___f_1950_, 1, v___y_1908_);
lean_closure_set(v___f_1950_, 2, v___x_1949_);
lean_closure_set(v___f_1950_, 3, v___f_1939_);
return l_Lean_Elab_Structural_withFunTypes___redArg(v___y_1908_, v___f_1950_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
}
}
else
{
uint8_t v_tag_1953_; 
lean_dec(v_numIndices_1934_);
lean_dec_ref(v___x_1925_);
lean_dec(v___y_1910_);
lean_dec(v___y_1908_);
lean_dec_ref(v_recArgInfos_1895_);
lean_dec_ref(v_xs_1894_);
lean_dec_ref(v_fixedParamPerms_1893_);
lean_dec_ref(v_preDefs_1892_);
v_tag_1953_ = 1;
struct lean_results_1 _res = {v___y_1936_, v_tag_1953_};
return _res;
}
}
}
else
{
uint8_t v_tag_1974_; 
lean_del_object(v___x_1918_);
lean_dec(v___y_1910_);
lean_dec(v___y_1908_);
lean_dec_ref(v_recArgInfos_1895_);
lean_dec_ref(v_xs_1894_);
lean_dec_ref(v_fixedParamPerms_1893_);
lean_dec_ref(v_preDefs_1892_);
v_tag_1974_ = 1;
struct lean_results_1 _res = {v___y_1921_, v_tag_1974_};
return _res;
}
}
}
else
{
uint8_t v_tag_1977_; 
lean_dec(v___y_1908_);
lean_dec_ref(v_recArgInfos_1895_);
lean_dec_ref(v_xs_1894_);
lean_dec_ref(v_fixedParamPerms_1893_);
lean_dec_ref(v_preDefs_1892_);
v_tag_1977_ = 1;
struct lean_results_1 _res = {v___y_1910_, v_tag_1977_};
return _res;
}
}
else
{
uint8_t v_tag_1978_; 
lean_dec_ref(v_recArgInfos_1895_);
lean_dec_ref(v_xs_1894_);
lean_dec_ref(v_fixedParamPerms_1893_);
lean_dec_ref(v_preDefs_1892_);
v_tag_1978_ = 1;
struct lean_results_1 _res = {v___y_1908_, v_tag_1978_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___boxed(lean_object* v_preDefs_1979_, lean_object* v_fixedParamPerms_1980_, lean_object* v_xs_1981_, lean_object* v_recArgInfos_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_){
_start:
{
lean_object* v_res_1988_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion(v_preDefs_1979_, v_fixedParamPerms_1980_, v_xs_1981_, v_recArgInfos_1982_, v_a_1983_, v_a_1984_, v_a_1985_, v_a_1986_);
v_res_1988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1988_, 0, _res.v0);
}
lean_dec(v_a_1986_);
lean_dec_ref(v_a_1985_);
lean_dec(v_a_1984_);
lean_dec_ref(v_a_1983_);
return v_res_1988_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2(lean_object* v_fixedParamPerms_1989_, lean_object* v_xs_1990_, lean_object* v_as_1991_, size_t v_sz_1992_, size_t v_i_1993_, lean_object* v_bs_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___redArg(v_fixedParamPerms_1989_, v_xs_1990_, v_sz_1992_, v_i_1993_, v_bs_1994_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2___boxed(lean_object* v_fixedParamPerms_2002_, lean_object* v_xs_2003_, lean_object* v_as_2004_, lean_object* v_sz_2005_, lean_object* v_i_2006_, lean_object* v_bs_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_){
_start:
{
size_t v_sz_boxed_2013_; size_t v_i_boxed_2014_; lean_object* v_res_2015_; 
v_sz_boxed_2013_ = lean_unbox_usize(v_sz_2005_);
lean_dec(v_sz_2005_);
v_i_boxed_2014_ = lean_unbox_usize(v_i_2006_);
lean_dec(v_i_2006_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__2(v_fixedParamPerms_2002_, v_xs_2003_, v_as_2004_, v_sz_boxed_2013_, v_i_boxed_2014_, v_bs_2007_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_);
v_res_2015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2015_, 0, _res.v0);
}
lean_dec(v___y_2011_);
lean_dec_ref(v___y_2010_);
lean_dec(v___y_2009_);
lean_dec_ref(v___y_2008_);
lean_dec_ref(v_as_2004_);
lean_dec_ref(v_fixedParamPerms_2002_);
return v_res_2015_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3(lean_object* v_fixedParamPerms_2016_, lean_object* v_xs_2017_, lean_object* v_as_2018_, size_t v_sz_2019_, size_t v_i_2020_, lean_object* v_bs_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___redArg(v_fixedParamPerms_2016_, v_xs_2017_, v_sz_2019_, v_i_2020_, v_bs_2021_, v___y_2022_, v___y_2023_, v___y_2024_, v___y_2025_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3___boxed(lean_object* v_fixedParamPerms_2029_, lean_object* v_xs_2030_, lean_object* v_as_2031_, lean_object* v_sz_2032_, lean_object* v_i_2033_, lean_object* v_bs_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
size_t v_sz_boxed_2040_; size_t v_i_boxed_2041_; lean_object* v_res_2042_; 
v_sz_boxed_2040_ = lean_unbox_usize(v_sz_2032_);
lean_dec(v_sz_2032_);
v_i_boxed_2041_ = lean_unbox_usize(v_i_2033_);
lean_dec(v_i_2033_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__3(v_fixedParamPerms_2029_, v_xs_2030_, v_as_2031_, v_sz_boxed_2040_, v_i_boxed_2041_, v_bs_2034_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_);
v_res_2042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2042_, 0, _res.v0);
}
lean_dec(v___y_2038_);
lean_dec_ref(v___y_2037_);
lean_dec(v___y_2036_);
lean_dec_ref(v___y_2035_);
lean_dec_ref(v_as_2031_);
lean_dec_ref(v_fixedParamPerms_2029_);
return v_res_2042_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14(lean_object* v_00_u03b3_2043_, lean_object* v_msg_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_){
_start:
{
return l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___redArg(v_msg_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_);
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14___boxed(lean_object* v_00_u03b3_2052_, lean_object* v_msg_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_){
_start:
{
lean_object* v_res_2059_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__14(v_00_u03b3_2052_, v_msg_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_);
v_res_2059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2059_, 0, _res.v0);
}
lean_dec(v___y_2057_);
lean_dec_ref(v___y_2056_);
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
return v_res_2059_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6(lean_object* v_00_u03b3_2060_, lean_object* v_00_u03b1_2061_, lean_object* v_f_2062_, lean_object* v_positions_2063_, lean_object* v_ys_2064_, lean_object* v_xs_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
return l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___redArg(v_f_2062_, v_positions_2063_, v_ys_2064_, v_xs_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6___boxed(lean_object* v_00_u03b3_2073_, lean_object* v_00_u03b1_2074_, lean_object* v_f_2075_, lean_object* v_positions_2076_, lean_object* v_ys_2077_, lean_object* v_xs_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v_res_2084_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6(v_00_u03b3_2073_, v_00_u03b1_2074_, v_f_2075_, v_positions_2076_, v_ys_2077_, v_xs_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_);
v_res_2084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2084_, 0, _res.v0);
}
lean_dec(v___y_2082_);
lean_dec_ref(v___y_2081_);
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
lean_dec_ref(v_xs_2078_);
lean_dec_ref(v_ys_2077_);
lean_dec_ref(v_positions_2076_);
return v_res_2084_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7(lean_object* v___x_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_funTypes_2088_, lean_object* v_as_2089_, size_t v_sz_2090_, size_t v_i_2091_, lean_object* v_bs_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___redArg(v___x_2085_, v_a_2086_, v_a_2087_, v_funTypes_2088_, v_sz_2090_, v_i_2091_, v_bs_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7___boxed(lean_object* v___x_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_funTypes_2103_, lean_object* v_as_2104_, lean_object* v_sz_2105_, lean_object* v_i_2106_, lean_object* v_bs_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_){
_start:
{
size_t v_sz_boxed_2113_; size_t v_i_boxed_2114_; lean_object* v_res_2115_; 
v_sz_boxed_2113_ = lean_unbox_usize(v_sz_2105_);
lean_dec(v_sz_2105_);
v_i_boxed_2114_ = lean_unbox_usize(v_i_2106_);
lean_dec(v_i_2106_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__7(v___x_2100_, v_a_2101_, v_a_2102_, v_funTypes_2103_, v_as_2104_, v_sz_boxed_2113_, v_i_boxed_2114_, v_bs_2107_, v___y_2108_, v___y_2109_, v___y_2110_, v___y_2111_);
v_res_2115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2115_, 0, _res.v0);
}
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
lean_dec(v___y_2109_);
lean_dec_ref(v___y_2108_);
lean_dec_ref(v_as_2104_);
return v_res_2115_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8(lean_object* v_fixedParamPerms_2116_, lean_object* v_xs_2117_, lean_object* v_as_2118_, size_t v_sz_2119_, size_t v_i_2120_, lean_object* v_bs_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg(v_fixedParamPerms_2116_, v_xs_2117_, v_sz_2119_, v_i_2120_, v_bs_2121_, v___y_2122_, v___y_2123_, v___y_2124_, v___y_2125_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___boxed(lean_object* v_fixedParamPerms_2129_, lean_object* v_xs_2130_, lean_object* v_as_2131_, lean_object* v_sz_2132_, lean_object* v_i_2133_, lean_object* v_bs_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_){
_start:
{
size_t v_sz_boxed_2140_; size_t v_i_boxed_2141_; lean_object* v_res_2142_; 
v_sz_boxed_2140_ = lean_unbox_usize(v_sz_2132_);
lean_dec(v_sz_2132_);
v_i_boxed_2141_ = lean_unbox_usize(v_i_2133_);
lean_dec(v_i_2133_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8(v_fixedParamPerms_2129_, v_xs_2130_, v_as_2131_, v_sz_boxed_2140_, v_i_boxed_2141_, v_bs_2134_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_2138_);
v_res_2142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2142_, 0, _res.v0);
}
lean_dec(v___y_2138_);
lean_dec_ref(v___y_2137_);
lean_dec(v___y_2136_);
lean_dec_ref(v___y_2135_);
lean_dec_ref(v_as_2131_);
return v_res_2142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12(lean_object* v_00_u03b1_2143_, lean_object* v_preDefs_2144_, lean_object* v_k_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_){
_start:
{
return l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(v_preDefs_2144_, v_k_2145_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___boxed(lean_object* v_00_u03b1_2153_, lean_object* v_preDefs_2154_, lean_object* v_k_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v_res_2161_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12(v_00_u03b1_2153_, v_preDefs_2154_, v_k_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_);
v_res_2161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2161_, 0, _res.v0);
}
lean_dec(v___y_2159_);
lean_dec_ref(v___y_2158_);
lean_dec(v___y_2157_);
lean_dec_ref(v___y_2156_);
return v_res_2161_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14(uint8_t v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_recArgInfos_2165_, lean_object* v___x_2166_, lean_object* v_preDefs_2167_, lean_object* v_a_2168_, lean_object* v_as_2169_, size_t v_sz_2170_, size_t v_i_2171_, lean_object* v_bs_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___redArg(v_a_2162_, v_a_2163_, v_a_2164_, v_recArgInfos_2165_, v___x_2166_, v_preDefs_2167_, v_a_2168_, v_sz_2170_, v_i_2171_, v_bs_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14___boxed(lean_object* v_a_2180_, lean_object* v_a_2181_, lean_object* v_a_2182_, lean_object* v_recArgInfos_2183_, lean_object* v___x_2184_, lean_object* v_preDefs_2185_, lean_object* v_a_2186_, lean_object* v_as_2187_, lean_object* v_sz_2188_, lean_object* v_i_2189_, lean_object* v_bs_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_){
_start:
{
uint8_t v_a_27157__boxed_2196_; size_t v_sz_boxed_2197_; size_t v_i_boxed_2198_; lean_object* v_res_2199_; 
v_a_27157__boxed_2196_ = lean_unbox(v_a_2180_);
v_sz_boxed_2197_ = lean_unbox_usize(v_sz_2188_);
lean_dec(v_sz_2188_);
v_i_boxed_2198_ = lean_unbox_usize(v_i_2189_);
lean_dec(v_i_2189_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__14(v_a_27157__boxed_2196_, v_a_2181_, v_a_2182_, v_recArgInfos_2183_, v___x_2184_, v_preDefs_2185_, v_a_2186_, v_as_2187_, v_sz_boxed_2197_, v_i_boxed_2198_, v_bs_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_);
v_res_2199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2199_, 0, _res.v0);
}
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
lean_dec(v___y_2192_);
lean_dec_ref(v___y_2191_);
lean_dec_ref(v_as_2187_);
lean_dec_ref(v_a_2182_);
lean_dec_ref(v_a_2181_);
return v_res_2199_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17_spec__30(lean_object* v_00_u03b2_2200_){
_start:
{
lean_object* v___x_2201_; 
v___x_2201_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2);
return v___x_2201_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17___redArg(){
_start:
{
lean_object* v___x_2203_; 
v___x_2203_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2);
return v___x_2203_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17___redArg___boxed(lean_object* v___dummy_2204_){
_start:
{
lean_object* v_res_2205_; 
v_res_2205_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17___redArg();
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__17(lean_object* v_00_u03b2_2206_){
_start:
{
lean_object* v___x_2207_; 
v___x_2207_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2, &l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg___closed__2);
return v___x_2207_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20(lean_object* v_preDefs_2208_, lean_object* v_xs_2209_, uint8_t v_a_2210_, lean_object* v___x_2211_, lean_object* v_as_2212_, size_t v_sz_2213_, size_t v_i_2214_, lean_object* v_bs_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___redArg(v_preDefs_2208_, v_xs_2209_, v_a_2210_, v___x_2211_, v_sz_2213_, v_i_2214_, v_bs_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20___boxed(lean_object* v_preDefs_2223_, lean_object* v_xs_2224_, lean_object* v_a_2225_, lean_object* v___x_2226_, lean_object* v_as_2227_, lean_object* v_sz_2228_, lean_object* v_i_2229_, lean_object* v_bs_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_){
_start:
{
uint8_t v_a_27202__boxed_2236_; size_t v_sz_boxed_2237_; size_t v_i_boxed_2238_; lean_object* v_res_2239_; 
v_a_27202__boxed_2236_ = lean_unbox(v_a_2225_);
v_sz_boxed_2237_ = lean_unbox_usize(v_sz_2228_);
lean_dec(v_sz_2228_);
v_i_boxed_2238_ = lean_unbox_usize(v_i_2229_);
lean_dec(v_i_2229_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__20(v_preDefs_2223_, v_xs_2224_, v_a_27202__boxed_2236_, v___x_2226_, v_as_2227_, v_sz_boxed_2237_, v_i_boxed_2238_, v_bs_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_);
v_res_2239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2239_, 0, _res.v0);
}
lean_dec(v___y_2234_);
lean_dec_ref(v___y_2233_);
lean_dec(v___y_2232_);
lean_dec_ref(v___y_2231_);
lean_dec_ref(v_as_2227_);
lean_dec_ref(v_xs_2224_);
return v_res_2239_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21(lean_object* v_a_2240_, lean_object* v_funTypes_2241_, lean_object* v_as_2242_, size_t v_sz_2243_, size_t v_i_2244_, lean_object* v_bs_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___redArg(v_a_2240_, v_funTypes_2241_, v_sz_2243_, v_i_2244_, v_bs_2245_, v___y_2246_, v___y_2247_, v___y_2248_, v___y_2249_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21___boxed(lean_object* v_a_2253_, lean_object* v_funTypes_2254_, lean_object* v_as_2255_, lean_object* v_sz_2256_, lean_object* v_i_2257_, lean_object* v_bs_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_){
_start:
{
size_t v_sz_boxed_2264_; size_t v_i_boxed_2265_; lean_object* v_res_2266_; 
v_sz_boxed_2264_ = lean_unbox_usize(v_sz_2256_);
lean_dec(v_sz_2256_);
v_i_boxed_2265_ = lean_unbox_usize(v_i_2257_);
lean_dec(v_i_2257_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__21(v_a_2253_, v_funTypes_2254_, v_as_2255_, v_sz_boxed_2264_, v_i_boxed_2265_, v_bs_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_);
v_res_2266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2266_, 0, _res.v0);
}
lean_dec(v___y_2262_);
lean_dec_ref(v___y_2261_);
lean_dec(v___y_2260_);
lean_dec_ref(v___y_2259_);
lean_dec_ref(v_as_2255_);
lean_dec_ref(v_funTypes_2254_);
lean_dec_ref(v_a_2253_);
return v_res_2266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22(lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_as_2269_, size_t v_sz_2270_, size_t v_i_2271_, lean_object* v_bs_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___redArg(v_a_2267_, v_a_2268_, v_sz_2270_, v_i_2271_, v_bs_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22___boxed(lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_as_2282_, lean_object* v_sz_2283_, lean_object* v_i_2284_, lean_object* v_bs_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_){
_start:
{
size_t v_sz_boxed_2291_; size_t v_i_boxed_2292_; lean_object* v_res_2293_; 
v_sz_boxed_2291_ = lean_unbox_usize(v_sz_2283_);
lean_dec(v_sz_2283_);
v_i_boxed_2292_ = lean_unbox_usize(v_i_2284_);
lean_dec(v_i_2284_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__22(v_a_2280_, v_a_2281_, v_as_2282_, v_sz_boxed_2291_, v_i_boxed_2292_, v_bs_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_);
v_res_2293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2293_, 0, _res.v0);
}
lean_dec(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2286_);
lean_dec_ref(v_as_2282_);
lean_dec_ref(v_a_2281_);
lean_dec_ref(v_a_2280_);
return v_res_2293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4(lean_object* v_00_u03b1_2294_, lean_object* v_msg_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg(v_msg_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___boxed(lean_object* v_00_u03b1_2303_, lean_object* v_msg_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_){
_start:
{
lean_object* v_res_2310_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4(v_00_u03b1_2303_, v_msg_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_);
v_res_2310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2310_, 0, _res.v0);
}
lean_dec(v___y_2308_);
lean_dec_ref(v___y_2307_);
lean_dec(v___y_2306_);
lean_dec_ref(v___y_2305_);
return v_res_2310_;
}
}
LEAN_EXPORT uint8_t l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9(lean_object* v_xs_2311_, lean_object* v_ys_2312_, lean_object* v_hsz_2313_, lean_object* v_x_2314_, lean_object* v_x_2315_){
_start:
{
uint8_t v___x_2316_; 
v___x_2316_ = l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___redArg(v_xs_2311_, v_ys_2312_, v_x_2314_);
return v___x_2316_;
}
}
LEAN_EXPORT lean_object* l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9___boxed(lean_object* v_xs_2317_, lean_object* v_ys_2318_, lean_object* v_hsz_2319_, lean_object* v_x_2320_, lean_object* v_x_2321_){
_start:
{
uint8_t v_res_2322_; lean_object* v_r_2323_; 
v_res_2322_ = l_Array_isEqvAux___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__9(v_xs_2317_, v_ys_2318_, v_hsz_2319_, v_x_2320_, v_x_2321_);
lean_dec_ref(v_ys_2318_);
lean_dec_ref(v_xs_2317_);
v_r_2323_ = lean_box(v_res_2322_);
return v_r_2323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10(lean_object* v_n_2324_, lean_object* v_as_2325_, size_t v_lo_2326_, size_t v_hi_2327_, size_t v_i_2328_, size_t v_k_2329_, lean_object* v_hli_2330_, lean_object* v_hik_2331_, lean_object* v_hkh_2332_, lean_object* v_hhn_2333_){
_start:
{
lean_object* v___x_2334_; 
v___x_2334_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___redArg(v_as_2325_, v_lo_2326_, v_hi_2327_, v_i_2328_, v_k_2329_);
return v___x_2334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10___boxed(lean_object* v_n_2335_, lean_object* v_as_2336_, lean_object* v_lo_2337_, lean_object* v_hi_2338_, lean_object* v_i_2339_, lean_object* v_k_2340_, lean_object* v_hli_2341_, lean_object* v_hik_2342_, lean_object* v_hkh_2343_, lean_object* v_hhn_2344_){
_start:
{
size_t v_lo_boxed_2345_; size_t v_hi_boxed_2346_; size_t v_i_boxed_2347_; size_t v_k_boxed_2348_; lean_object* v_res_2349_; 
v_lo_boxed_2345_ = lean_unbox_usize(v_lo_2337_);
lean_dec(v_lo_2337_);
v_hi_boxed_2346_ = lean_unbox_usize(v_hi_2338_);
lean_dec(v_hi_2338_);
v_i_boxed_2347_ = lean_unbox_usize(v_i_2339_);
lean_dec(v_i_2339_);
v_k_boxed_2348_ = lean_unbox_usize(v_k_2340_);
lean_dec(v_k_2340_);
v_res_2349_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Structural_Positions_groupAndSort___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__5_spec__10(v_n_2335_, v_as_2336_, v_lo_boxed_2345_, v_hi_boxed_2346_, v_i_boxed_2347_, v_k_boxed_2348_, v_hli_2341_, v_hik_2342_, v_hkh_2343_, v_hhn_2344_);
lean_dec(v_n_2335_);
return v_res_2349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15(lean_object* v_00_u03b1_2350_, lean_object* v_00_u03b3_2351_, lean_object* v_xs_2352_, lean_object* v_f_2353_, lean_object* v_as_2354_, lean_object* v_bs_2355_, lean_object* v_i_2356_, lean_object* v_cs_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_){
_start:
{
return l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___redArg(v_xs_2352_, v_f_2353_, v_as_2354_, v_bs_2355_, v_i_2356_, v_cs_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15___boxed(lean_object* v_00_u03b1_2365_, lean_object* v_00_u03b3_2366_, lean_object* v_xs_2367_, lean_object* v_f_2368_, lean_object* v_as_2369_, lean_object* v_bs_2370_, lean_object* v_i_2371_, lean_object* v_cs_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_){
_start:
{
lean_object* v_res_2378_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Elab_Structural_Positions_mapMwith___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__6_spec__15(v_00_u03b1_2365_, v_00_u03b3_2366_, v_xs_2367_, v_f_2368_, v_as_2369_, v_bs_2370_, v_i_2371_, v_cs_2372_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_);
v_res_2378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2378_, 0, _res.v0);
}
lean_dec(v___y_2376_);
lean_dec_ref(v___y_2375_);
lean_dec(v___y_2374_);
lean_dec_ref(v___y_2373_);
lean_dec_ref(v_bs_2370_);
lean_dec_ref(v_as_2369_);
lean_dec_ref(v_xs_2367_);
return v_res_2378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23(lean_object* v_00_u03b1_2379_, lean_object* v_env_2380_, lean_object* v_x_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_){
_start:
{
return l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___redArg(v_env_2380_, v_x_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_);
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23___boxed(lean_object* v_00_u03b1_2389_, lean_object* v_env_2390_, lean_object* v_x_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_){
_start:
{
lean_object* v_res_2397_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23(v_00_u03b1_2389_, v_env_2390_, v_x_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_);
v_res_2397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2397_, 0, _res.v0);
}
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2394_);
lean_dec(v___y_2393_);
lean_dec_ref(v___y_2392_);
return v_res_2397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33(lean_object* v_declName_2398_, uint8_t v_s_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_){
_start:
{
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___redArg(v_declName_2398_, v_s_2399_, v___y_2401_, v___y_2403_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33___boxed(lean_object* v_declName_2407_, lean_object* v_s_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_){
_start:
{
uint8_t v_s_boxed_2414_; lean_object* v_res_2415_; 
v_s_boxed_2414_ = lean_unbox(v_s_2408_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__19_spec__33(v_declName_2407_, v_s_boxed_2414_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_);
v_res_2415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2415_, 0, _res.v0);
}
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
lean_dec(v___y_2410_);
lean_dec_ref(v___y_2409_);
return v_res_2415_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25(lean_object* v_env_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_){
_start:
{
return l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___redArg(v_env_2416_, v___y_2418_, v___y_2420_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25___boxed(lean_object* v_env_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_){
_start:
{
lean_object* v_res_2430_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_withEnv___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12_spec__23_spec__25(v_env_2424_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_);
v_res_2430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2430_, 0, _res.v0);
}
lean_dec(v___y_2428_);
lean_dec_ref(v___y_2427_);
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2425_);
return v_res_2430_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__0(lean_object* v_x_2431_){
_start:
{
uint8_t v___x_2432_; 
v___x_2432_ = 0;
return v___x_2432_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__0___boxed(lean_object* v_x_2433_){
_start:
{
uint8_t v_res_2434_; lean_object* v_r_2435_; 
v_res_2434_ = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__0(v_x_2433_);
lean_dec(v_x_2433_);
v_r_2435_ = lean_box(v_res_2434_);
return v_r_2435_;
}
}
LEAN_EXPORT uint8_t l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__1(lean_object* v_fvarId_2436_, lean_object* v_x_2437_){
_start:
{
uint8_t v___x_2438_; 
v___x_2438_ = l_Lean_instBEqFVarId_beq(v_fvarId_2436_, v_x_2437_);
return v___x_2438_;
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__1___boxed(lean_object* v_fvarId_2439_, lean_object* v_x_2440_){
_start:
{
uint8_t v_res_2441_; lean_object* v_r_2442_; 
v_res_2441_ = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__1(v_fvarId_2439_, v_x_2440_);
lean_dec(v_x_2440_);
lean_dec(v_fvarId_2439_);
v_r_2442_ = lean_box(v_res_2441_);
return v_r_2442_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; 
v___x_2444_ = lean_box(0);
v___x_2445_ = lean_unsigned_to_nat(16u);
v___x_2446_ = lean_mk_array(v___x_2445_, v___x_2444_);
return v___x_2446_;
}
}
static lean_object* _init_l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; 
v___x_2447_ = lean_obj_once(&l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__1, &l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__1_once, _init_l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__1);
v___x_2448_ = lean_unsigned_to_nat(0u);
v___x_2449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2449_, 0, v___x_2448_);
lean_ctor_set(v___x_2449_, 1, v___x_2447_);
return v___x_2449_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg(lean_object* v_e_2450_, lean_object* v_fvarId_2451_, lean_object* v___y_2452_){
_start:
{
lean_object* v___f_2454_; lean_object* v___f_2455_; lean_object* v___x_2456_; uint8_t v_fst_2458_; lean_object* v_mctx_2459_; lean_object* v___y_2477_; lean_object* v_mctx_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; 
v___f_2454_ = ((lean_object*)(l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__0));
v___f_2455_ = lean_alloc_closure((void*)(l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2455_, 0, v_fvarId_2451_);
v___x_2456_ = lean_st_ref_get(v___y_2452_);
v_mctx_2482_ = lean_ctor_get(v___x_2456_, 0);
lean_inc_ref_n(v_mctx_2482_, 2);
lean_dec(v___x_2456_);
v___x_2483_ = lean_obj_once(&l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__2, &l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__2_once, _init_l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___closed__2);
v___x_2484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2484_, 0, v___x_2483_);
lean_ctor_set(v___x_2484_, 1, v_mctx_2482_);
v___x_2485_ = l_Lean_Expr_hasFVar(v_e_2450_);
if (v___x_2485_ == 0)
{
uint8_t v___x_2486_; 
v___x_2486_ = l_Lean_Expr_hasMVar(v_e_2450_);
if (v___x_2486_ == 0)
{
lean_dec_ref_known(v___x_2484_, 2);
lean_dec_ref(v___f_2455_);
lean_dec_ref(v_e_2450_);
v_fst_2458_ = v___x_2486_;
v_mctx_2459_ = v_mctx_2482_;
goto v___jp_2457_;
}
else
{
lean_object* v___x_2487_; 
lean_dec_ref(v_mctx_2482_);
v___x_2487_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_2455_, v___f_2454_, v_e_2450_, v___x_2484_);
v___y_2477_ = v___x_2487_;
goto v___jp_2476_;
}
}
else
{
lean_object* v___x_2488_; 
lean_dec_ref(v_mctx_2482_);
v___x_2488_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_2455_, v___f_2454_, v_e_2450_, v___x_2484_);
v___y_2477_ = v___x_2488_;
goto v___jp_2476_;
}
v___jp_2457_:
{
lean_object* v___x_2460_; lean_object* v_cache_2461_; lean_object* v_zetaDeltaFVarIds_2462_; lean_object* v_postponed_2463_; lean_object* v_diag_2464_; lean_object* v___x_2466_; uint8_t v_isShared_2467_; uint8_t v_isSharedCheck_2474_; 
v___x_2460_ = lean_st_ref_take(v___y_2452_);
v_cache_2461_ = lean_ctor_get(v___x_2460_, 1);
v_zetaDeltaFVarIds_2462_ = lean_ctor_get(v___x_2460_, 2);
v_postponed_2463_ = lean_ctor_get(v___x_2460_, 3);
v_diag_2464_ = lean_ctor_get(v___x_2460_, 4);
v_isSharedCheck_2474_ = !lean_is_exclusive(v___x_2460_);
if (v_isSharedCheck_2474_ == 0)
{
lean_object* v_unused_2475_; 
v_unused_2475_ = lean_ctor_get(v___x_2460_, 0);
lean_dec(v_unused_2475_);
v___x_2466_ = v___x_2460_;
v_isShared_2467_ = v_isSharedCheck_2474_;
goto v_resetjp_2465_;
}
else
{
lean_inc(v_diag_2464_);
lean_inc(v_postponed_2463_);
lean_inc(v_zetaDeltaFVarIds_2462_);
lean_inc(v_cache_2461_);
lean_dec(v___x_2460_);
v___x_2466_ = lean_box(0);
v_isShared_2467_ = v_isSharedCheck_2474_;
goto v_resetjp_2465_;
}
v_resetjp_2465_:
{
lean_object* v___x_2469_; 
if (v_isShared_2467_ == 0)
{
lean_ctor_set(v___x_2466_, 0, v_mctx_2459_);
v___x_2469_ = v___x_2466_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2473_; 
v_reuseFailAlloc_2473_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2473_, 0, v_mctx_2459_);
lean_ctor_set(v_reuseFailAlloc_2473_, 1, v_cache_2461_);
lean_ctor_set(v_reuseFailAlloc_2473_, 2, v_zetaDeltaFVarIds_2462_);
lean_ctor_set(v_reuseFailAlloc_2473_, 3, v_postponed_2463_);
lean_ctor_set(v_reuseFailAlloc_2473_, 4, v_diag_2464_);
v___x_2469_ = v_reuseFailAlloc_2473_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
lean_object* v___x_2470_; uint8_t v_tag_2471_; lean_object* v___x_2472_; 
v___x_2470_ = lean_st_ref_put(v___y_2452_, v___x_2469_);
v_tag_2471_ = 0;
v___x_2472_ = lean_box(v_fst_2458_);
struct lean_results_1 _res = {v___x_2472_, v_tag_2471_};
return _res;
}
}
}
v___jp_2476_:
{
lean_object* v_snd_2478_; lean_object* v_fst_2479_; lean_object* v_mctx_2480_; uint8_t v___x_2481_; 
v_snd_2478_ = lean_ctor_get(v___y_2477_, 1);
lean_inc(v_snd_2478_);
v_fst_2479_ = lean_ctor_get(v___y_2477_, 0);
lean_inc(v_fst_2479_);
lean_dec_ref(v___y_2477_);
v_mctx_2480_ = lean_ctor_get(v_snd_2478_, 1);
lean_inc_ref(v_mctx_2480_);
lean_dec(v_snd_2478_);
v___x_2481_ = lean_unbox(v_fst_2479_);
lean_dec(v_fst_2479_);
v_fst_2458_ = v___x_2481_;
v_mctx_2459_ = v_mctx_2480_;
goto v___jp_2457_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg___boxed(lean_object* v_e_2489_, lean_object* v_fvarId_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_){
_start:
{
lean_object* v_res_2493_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg(v_e_2489_, v_fvarId_2490_, v___y_2491_);
v_res_2493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2493_, 0, _res.v0);
}
lean_dec(v___y_2491_);
return v_res_2493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5(lean_object* v_e_2494_, lean_object* v_fvarId_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_){
_start:
{
return l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg(v_e_2494_, v_fvarId_2495_, v___y_2497_);
}
}
LEAN_EXPORT lean_object* l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___boxed(lean_object* v_e_2503_, lean_object* v_fvarId_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_){
_start:
{
lean_object* v_res_2510_; 
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5(v_e_2503_, v_fvarId_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
v_res_2510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2510_, 0, _res.v0);
}
lean_dec(v___y_2508_);
lean_dec_ref(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec_ref(v___y_2505_);
return v_res_2510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg___lam__0(lean_object* v_k_2511_, lean_object* v_b_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_){
_start:
{
lean_object* v___x_2518_; 
lean_inc(v___y_2516_);
lean_inc_ref(v___y_2515_);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
v___x_2518_ = lean_apply_6(v_k_2511_, v_b_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2518_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2518_);
lean_dec_ref(v___x_2518_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg___lam__0___boxed(lean_object* v_k_2519_, lean_object* v_b_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_, lean_object* v___y_2525_){
_start:
{
lean_object* v_res_2526_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg___lam__0(v_k_2519_, v_b_2520_, v___y_2521_, v___y_2522_, v___y_2523_, v___y_2524_);
v_res_2526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2526_, 0, _res.v0);
}
lean_dec(v___y_2524_);
lean_dec_ref(v___y_2523_);
lean_dec(v___y_2522_);
lean_dec_ref(v___y_2521_);
return v_res_2526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg(lean_object* v_perm_2527_, lean_object* v_type_2528_, lean_object* v_k_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_){
_start:
{
lean_object* v___f_2535_; lean_object* v___y_2536_; uint8_t v___y_2537_; 
v___f_2535_ = lean_alloc_closure((void*)(l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2535_, 0, v_k_2529_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_FixedParams_0__Lean_Elab_FixedParamPerm_forallTelescopeImpl(lean_box(0), v_perm_2527_, v_type_2528_, v___f_2535_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_);
v___y_2536_ = _res.v0;
v___y_2537_ = _res.v1;
}
if (v___y_2537_ == 0)
{
uint8_t v_tag_2538_; 
v_tag_2538_ = 0;
struct lean_results_1 _res = {v___y_2536_, v_tag_2538_};
return _res;
}
else
{
uint8_t v_tag_2539_; 
v_tag_2539_ = 1;
struct lean_results_1 _res = {v___y_2536_, v_tag_2539_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg___boxed(lean_object* v_perm_2540_, lean_object* v_type_2541_, lean_object* v_k_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_){
_start:
{
lean_object* v_res_2548_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg(v_perm_2540_, v_type_2541_, v_k_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_);
v_res_2548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2548_, 0, _res.v0);
}
lean_dec(v___y_2546_);
lean_dec_ref(v___y_2545_);
lean_dec(v___y_2544_);
lean_dec_ref(v___y_2543_);
return v_res_2548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13(lean_object* v_00_u03b1_2549_, lean_object* v_perm_2550_, lean_object* v_type_2551_, lean_object* v_k_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_){
_start:
{
return l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg(v_perm_2550_, v_type_2551_, v_k_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___boxed(lean_object* v_00_u03b1_2560_, lean_object* v_perm_2561_, lean_object* v_type_2562_, lean_object* v_k_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
lean_object* v_res_2569_; 
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13(v_00_u03b1_2560_, v_perm_2561_, v_type_2562_, v_k_2563_, v___y_2564_, v___y_2565_, v___y_2566_, v___y_2567_);
v_res_2569_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2569_, 0, _res.v0);
}
lean_dec(v___y_2567_);
lean_dec_ref(v___y_2566_);
lean_dec(v___y_2565_);
lean_dec_ref(v___y_2564_);
return v_res_2569_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__1(lean_object* v_a_2570_, lean_object* v_fst_2571_, lean_object* v_fst_2572_, lean_object* v___x_2573_, lean_object* v___x_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_){
_start:
{
lean_object* v___y_2580_; uint8_t v___y_2581_; 
lean_inc_ref(v_fst_2571_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion(v_a_2570_, v_fst_2571_, v_fst_2572_, v___x_2573_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_);
v___y_2580_ = _res.v0;
v___y_2581_ = _res.v1;
}
if (v___y_2581_ == 0)
{
lean_object* v___x_2582_; lean_object* v___x_2583_; uint8_t v_tag_2584_; 
v___x_2582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2582_, 0, v___y_2580_);
lean_ctor_set(v___x_2582_, 1, v_fst_2571_);
v___x_2583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2583_, 0, v___x_2574_);
lean_ctor_set(v___x_2583_, 1, v___x_2582_);
v_tag_2584_ = 0;
struct lean_results_1 _res = {v___x_2583_, v_tag_2584_};
return _res;
}
else
{
uint8_t v_tag_2585_; 
lean_dec_ref(v___x_2574_);
lean_dec_ref(v_fst_2571_);
v_tag_2585_ = 1;
struct lean_results_1 _res = {v___y_2580_, v_tag_2585_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__1___boxed(lean_object* v_a_2586_, lean_object* v_fst_2587_, lean_object* v_fst_2588_, lean_object* v___x_2589_, lean_object* v___x_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_){
_start:
{
lean_object* v_res_2596_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__1(v_a_2586_, v_fst_2587_, v_fst_2588_, v___x_2589_, v___x_2590_, v___y_2591_, v___y_2592_, v___y_2593_, v___y_2594_);
v_res_2596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2596_, 0, _res.v0);
}
lean_dec(v___y_2594_);
lean_dec_ref(v___y_2593_);
lean_dec(v___y_2592_);
lean_dec_ref(v___y_2591_);
return v_res_2596_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__3(size_t v_sz_2597_, size_t v_i_2598_, lean_object* v_bs_2599_){
_start:
{
uint8_t v___x_2600_; 
v___x_2600_ = lean_usize_dec_lt(v_i_2598_, v_sz_2597_);
if (v___x_2600_ == 0)
{
return v_bs_2599_;
}
else
{
lean_object* v_v_2601_; lean_object* v___x_2602_; lean_object* v_bs_x27_2603_; lean_object* v___x_2604_; size_t v___x_2605_; size_t v___x_2606_; lean_object* v___x_2607_; 
v_v_2601_ = lean_array_uget(v_bs_2599_, v_i_2598_);
v___x_2602_ = lean_unsigned_to_nat(0u);
v_bs_x27_2603_ = lean_array_uset(v_bs_2599_, v_i_2598_, v___x_2602_);
v___x_2604_ = l_Lean_Elab_Structural_RecArgInfo_indicesAndRecArgPos(v_v_2601_);
v___x_2605_ = ((size_t)1ULL);
v___x_2606_ = lean_usize_add(v_i_2598_, v___x_2605_);
v___x_2607_ = lean_array_uset(v_bs_x27_2603_, v_i_2598_, v___x_2604_);
v_i_2598_ = v___x_2606_;
v_bs_2599_ = v___x_2607_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__3___boxed(lean_object* v_sz_2609_, lean_object* v_i_2610_, lean_object* v_bs_2611_){
_start:
{
size_t v_sz_boxed_2612_; size_t v_i_boxed_2613_; lean_object* v_res_2614_; 
v_sz_boxed_2612_ = lean_unbox_usize(v_sz_2609_);
lean_dec(v_sz_2609_);
v_i_boxed_2613_ = lean_unbox_usize(v_i_2610_);
lean_dec(v_i_2610_);
v_res_2614_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__3(v_sz_boxed_2612_, v_i_boxed_2613_, v_bs_2611_);
return v_res_2614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___redArg(lean_object* v_lctx_2615_, lean_object* v_localInsts_2616_, lean_object* v_x_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
lean_object* v___y_2623_; uint8_t v___y_2624_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_2615_, v_localInsts_2616_, v_x_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_);
v___y_2623_ = _res.v0;
v___y_2624_ = _res.v1;
}
if (v___y_2624_ == 0)
{
uint8_t v_tag_2625_; 
v_tag_2625_ = 0;
struct lean_results_1 _res = {v___y_2623_, v_tag_2625_};
return _res;
}
else
{
uint8_t v_tag_2626_; 
v_tag_2626_ = 1;
struct lean_results_1 _res = {v___y_2623_, v_tag_2626_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___redArg___boxed(lean_object* v_lctx_2627_, lean_object* v_localInsts_2628_, lean_object* v_x_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_){
_start:
{
lean_object* v_res_2635_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___redArg(v_lctx_2627_, v_localInsts_2628_, v_x_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_);
v_res_2635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2635_, 0, _res.v0);
}
lean_dec(v___y_2633_);
lean_dec_ref(v___y_2632_);
lean_dec(v___y_2631_);
lean_dec_ref(v___y_2630_);
return v_res_2635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__12(lean_object* v_as_2636_, size_t v_i_2637_, size_t v_stop_2638_, lean_object* v_b_2639_){
_start:
{
uint8_t v___x_2640_; 
v___x_2640_ = lean_usize_dec_eq(v_i_2637_, v_stop_2638_);
if (v___x_2640_ == 0)
{
lean_object* v___x_2641_; lean_object* v___x_2642_; size_t v___x_2643_; size_t v___x_2644_; 
v___x_2641_ = lean_array_uget_borrowed(v_as_2636_, v_i_2637_);
v___x_2642_ = l_Lean_LocalContext_erase(v_b_2639_, v___x_2641_);
v___x_2643_ = ((size_t)1ULL);
v___x_2644_ = lean_usize_add(v_i_2637_, v___x_2643_);
v_i_2637_ = v___x_2644_;
v_b_2639_ = v___x_2642_;
goto _start;
}
else
{
return v_b_2639_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__12___boxed(lean_object* v_as_2646_, lean_object* v_i_2647_, lean_object* v_stop_2648_, lean_object* v_b_2649_){
_start:
{
size_t v_i_boxed_2650_; size_t v_stop_boxed_2651_; lean_object* v_res_2652_; 
v_i_boxed_2650_ = lean_unbox_usize(v_i_2647_);
lean_dec(v_i_2647_);
v_stop_boxed_2651_ = lean_unbox_usize(v_stop_2648_);
lean_dec(v_stop_2648_);
v_res_2652_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__12(v_as_2646_, v_i_boxed_2650_, v_stop_boxed_2651_, v_b_2649_);
lean_dec_ref(v_as_2646_);
return v_res_2652_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9_spec__11(lean_object* v_a_2653_, lean_object* v_as_2654_, size_t v_i_2655_, size_t v_stop_2656_){
_start:
{
uint8_t v___x_2657_; 
v___x_2657_ = lean_usize_dec_eq(v_i_2655_, v_stop_2656_);
if (v___x_2657_ == 0)
{
lean_object* v___x_2658_; uint8_t v___x_2659_; 
v___x_2658_ = lean_array_uget_borrowed(v_as_2654_, v_i_2655_);
v___x_2659_ = l_Lean_instBEqFVarId_beq(v_a_2653_, v___x_2658_);
if (v___x_2659_ == 0)
{
size_t v___x_2660_; size_t v___x_2661_; 
v___x_2660_ = ((size_t)1ULL);
v___x_2661_ = lean_usize_add(v_i_2655_, v___x_2660_);
v_i_2655_ = v___x_2661_;
goto _start;
}
else
{
return v___x_2659_;
}
}
else
{
uint8_t v___x_2663_; 
v___x_2663_ = 0;
return v___x_2663_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9_spec__11___boxed(lean_object* v_a_2664_, lean_object* v_as_2665_, lean_object* v_i_2666_, lean_object* v_stop_2667_){
_start:
{
size_t v_i_boxed_2668_; size_t v_stop_boxed_2669_; uint8_t v_res_2670_; lean_object* v_r_2671_; 
v_i_boxed_2668_ = lean_unbox_usize(v_i_2666_);
lean_dec(v_i_2666_);
v_stop_boxed_2669_ = lean_unbox_usize(v_stop_2667_);
lean_dec(v_stop_2667_);
v_res_2670_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9_spec__11(v_a_2664_, v_as_2665_, v_i_boxed_2668_, v_stop_boxed_2669_);
lean_dec_ref(v_as_2665_);
lean_dec(v_a_2664_);
v_r_2671_ = lean_box(v_res_2670_);
return v_r_2671_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9(lean_object* v_as_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v___x_2674_; lean_object* v___x_2675_; uint8_t v___x_2676_; 
v___x_2674_ = lean_unsigned_to_nat(0u);
v___x_2675_ = lean_array_get_size(v_as_2672_);
v___x_2676_ = lean_nat_dec_lt(v___x_2674_, v___x_2675_);
if (v___x_2676_ == 0)
{
return v___x_2676_;
}
else
{
size_t v___x_2677_; size_t v___x_2678_; uint8_t v___x_2679_; 
v___x_2677_ = ((size_t)0ULL);
v___x_2678_ = lean_usize_of_nat(v___x_2675_);
v___x_2679_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9_spec__11(v_a_2673_, v_as_2672_, v___x_2677_, v___x_2678_);
return v___x_2679_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9___boxed(lean_object* v_as_2680_, lean_object* v_a_2681_){
_start:
{
uint8_t v_res_2682_; lean_object* v_r_2683_; 
v_res_2682_ = l_Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9(v_as_2680_, v_a_2681_);
lean_dec(v_a_2681_);
lean_dec_ref(v_as_2680_);
v_r_2683_ = lean_box(v_res_2682_);
return v_r_2683_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__11(lean_object* v_fvarIds_2684_, lean_object* v_as_2685_, size_t v_i_2686_, size_t v_stop_2687_, lean_object* v_b_2688_){
_start:
{
lean_object* v___y_2690_; uint8_t v___x_2694_; 
v___x_2694_ = lean_usize_dec_eq(v_i_2686_, v_stop_2687_);
if (v___x_2694_ == 0)
{
lean_object* v___x_2695_; lean_object* v_fvar_2696_; 
v___x_2695_ = lean_array_uget_borrowed(v_as_2685_, v_i_2686_);
v_fvar_2696_ = lean_ctor_get(v___x_2695_, 1);
if (lean_ptr_tag(v_fvar_2696_) == 1)
{
lean_object* v_fvarId_2697_; uint8_t v___x_2698_; 
v_fvarId_2697_ = lean_ctor_get(v_fvar_2696_, 0);
v___x_2698_ = l_Array_contains___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__9(v_fvarIds_2684_, v_fvarId_2697_);
if (v___x_2698_ == 0)
{
lean_object* v___x_2699_; 
lean_inc(v___x_2695_);
v___x_2699_ = lean_array_push(v_b_2688_, v___x_2695_);
v___y_2690_ = v___x_2699_;
goto v___jp_2689_;
}
else
{
v___y_2690_ = v_b_2688_;
goto v___jp_2689_;
}
}
else
{
lean_object* v___x_2700_; 
lean_inc(v___x_2695_);
v___x_2700_ = lean_array_push(v_b_2688_, v___x_2695_);
v___y_2690_ = v___x_2700_;
goto v___jp_2689_;
}
}
else
{
return v_b_2688_;
}
v___jp_2689_:
{
size_t v___x_2691_; size_t v___x_2692_; 
v___x_2691_ = ((size_t)1ULL);
v___x_2692_ = lean_usize_add(v_i_2686_, v___x_2691_);
v_i_2686_ = v___x_2692_;
v_b_2688_ = v___y_2690_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__11___boxed(lean_object* v_fvarIds_2701_, lean_object* v_as_2702_, lean_object* v_i_2703_, lean_object* v_stop_2704_, lean_object* v_b_2705_){
_start:
{
size_t v_i_boxed_2706_; size_t v_stop_boxed_2707_; lean_object* v_res_2708_; 
v_i_boxed_2706_ = lean_unbox_usize(v_i_2703_);
lean_dec(v_i_2703_);
v_stop_boxed_2707_ = lean_unbox_usize(v_stop_2704_);
lean_dec(v_stop_2704_);
v_res_2708_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__11(v_fvarIds_2701_, v_as_2702_, v_i_boxed_2706_, v_stop_boxed_2707_, v_b_2705_);
lean_dec_ref(v_as_2702_);
lean_dec_ref(v_fvarIds_2701_);
return v_res_2708_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg(lean_object* v_fvarIds_2711_, lean_object* v_k_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
lean_object* v_lctx_2718_; lean_object* v_localInstances_2719_; lean_object* v___y_2721_; lean_object* v___x_2733_; lean_object* v___x_2734_; uint8_t v___x_2735_; 
v_lctx_2718_ = lean_ctor_get(v___y_2713_, 2);
v_localInstances_2719_ = lean_ctor_get(v___y_2713_, 3);
v___x_2733_ = lean_unsigned_to_nat(0u);
v___x_2734_ = lean_array_get_size(v_fvarIds_2711_);
v___x_2735_ = lean_nat_dec_lt(v___x_2733_, v___x_2734_);
if (v___x_2735_ == 0)
{
lean_inc_ref(v_lctx_2718_);
v___y_2721_ = v_lctx_2718_;
goto v___jp_2720_;
}
else
{
size_t v___x_2736_; size_t v___x_2737_; lean_object* v___x_2738_; 
v___x_2736_ = ((size_t)0ULL);
v___x_2737_ = lean_usize_of_nat(v___x_2734_);
lean_inc_ref(v_lctx_2718_);
v___x_2738_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__12(v_fvarIds_2711_, v___x_2736_, v___x_2737_, v_lctx_2718_);
v___y_2721_ = v___x_2738_;
goto v___jp_2720_;
}
v___jp_2720_:
{
lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; uint8_t v___x_2725_; 
v___x_2722_ = lean_unsigned_to_nat(0u);
v___x_2723_ = lean_array_get_size(v_localInstances_2719_);
v___x_2724_ = ((lean_object*)(l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg___closed__0));
v___x_2725_ = lean_nat_dec_lt(v___x_2722_, v___x_2723_);
if (v___x_2725_ == 0)
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___redArg(v___y_2721_, v___x_2724_, v_k_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_);
}
else
{
size_t v___x_2728_; size_t v___x_2729_; lean_object* v___x_2730_; 
v___x_2728_ = ((size_t)0ULL);
v___x_2729_ = lean_usize_of_nat(v___x_2723_);
v___x_2730_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__11(v_fvarIds_2711_, v_localInstances_2719_, v___x_2728_, v___x_2729_, v___x_2724_);
return l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___redArg(v___y_2721_, v___x_2730_, v_k_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg___boxed(lean_object* v_fvarIds_2739_, lean_object* v_k_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_){
_start:
{
lean_object* v_res_2746_; 
{
struct lean_results_1 _res = l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg(v_fvarIds_2739_, v_k_2740_, v___y_2741_, v___y_2742_, v___y_2743_, v___y_2744_);
v_res_2746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2746_, 0, _res.v0);
}
lean_dec(v___y_2744_);
lean_dec_ref(v___y_2743_);
lean_dec(v___y_2742_);
lean_dec_ref(v___y_2741_);
lean_dec_ref(v_fvarIds_2739_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14_spec__17_spec__21(lean_object* v_x_2747_, lean_object* v_x_2748_, lean_object* v_x_2749_){
_start:
{
if (!lean_is_scalar(v_x_2749_))
{
lean_object* v_head_2750_; lean_object* v_tail_2751_; lean_object* v___x_2753_; uint8_t v_isShared_2754_; uint8_t v_isSharedCheck_2761_; 
v_head_2750_ = lean_ctor_get(v_x_2749_, 0);
v_tail_2751_ = lean_ctor_get(v_x_2749_, 1);
v_isSharedCheck_2761_ = !lean_is_exclusive(v_x_2749_);
if (v_isSharedCheck_2761_ == 0)
{
v___x_2753_ = v_x_2749_;
v_isShared_2754_ = v_isSharedCheck_2761_;
goto v_resetjp_2752_;
}
else
{
lean_inc(v_tail_2751_);
lean_inc(v_head_2750_);
lean_dec(v_x_2749_);
v___x_2753_ = lean_box(0);
v_isShared_2754_ = v_isSharedCheck_2761_;
goto v_resetjp_2752_;
}
v_resetjp_2752_:
{
lean_object* v___x_2756_; 
lean_inc(v_x_2747_);
if (v_isShared_2754_ == 0)
{
lean_ctor_set_tag(v___x_2753_, 5);
lean_ctor_set(v___x_2753_, 1, v_x_2747_);
lean_ctor_set(v___x_2753_, 0, v_x_2748_);
v___x_2756_ = v___x_2753_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2760_; 
v_reuseFailAlloc_2760_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2760_, 0, v_x_2748_);
lean_ctor_set(v_reuseFailAlloc_2760_, 1, v_x_2747_);
v___x_2756_ = v_reuseFailAlloc_2760_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
lean_object* v___x_2757_; lean_object* v___x_2758_; 
v___x_2757_ = l_Lean_Elab_Structural_instReprRecArgInfo_repr___redArg(v_head_2750_);
v___x_2758_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2758_, 0, v___x_2756_);
lean_ctor_set(v___x_2758_, 1, v___x_2757_);
v_x_2748_ = v___x_2758_;
v_x_2749_ = v_tail_2751_;
goto _start;
}
}
}
else
{
lean_dec(v_x_2747_);
return v_x_2748_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14_spec__17(lean_object* v_x_2762_, lean_object* v_x_2763_, lean_object* v_x_2764_){
_start:
{
if (!lean_is_scalar(v_x_2764_))
{
lean_object* v_head_2765_; lean_object* v_tail_2766_; lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2776_; 
v_head_2765_ = lean_ctor_get(v_x_2764_, 0);
v_tail_2766_ = lean_ctor_get(v_x_2764_, 1);
v_isSharedCheck_2776_ = !lean_is_exclusive(v_x_2764_);
if (v_isSharedCheck_2776_ == 0)
{
v___x_2768_ = v_x_2764_;
v_isShared_2769_ = v_isSharedCheck_2776_;
goto v_resetjp_2767_;
}
else
{
lean_inc(v_tail_2766_);
lean_inc(v_head_2765_);
lean_dec(v_x_2764_);
v___x_2768_ = lean_box(0);
v_isShared_2769_ = v_isSharedCheck_2776_;
goto v_resetjp_2767_;
}
v_resetjp_2767_:
{
lean_object* v___x_2771_; 
lean_inc(v_x_2762_);
if (v_isShared_2769_ == 0)
{
lean_ctor_set_tag(v___x_2768_, 5);
lean_ctor_set(v___x_2768_, 1, v_x_2762_);
lean_ctor_set(v___x_2768_, 0, v_x_2763_);
v___x_2771_ = v___x_2768_;
goto v_reusejp_2770_;
}
else
{
lean_object* v_reuseFailAlloc_2775_; 
v_reuseFailAlloc_2775_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2775_, 0, v_x_2763_);
lean_ctor_set(v_reuseFailAlloc_2775_, 1, v_x_2762_);
v___x_2771_ = v_reuseFailAlloc_2775_;
goto v_reusejp_2770_;
}
v_reusejp_2770_:
{
lean_object* v___x_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; 
v___x_2772_ = l_Lean_Elab_Structural_instReprRecArgInfo_repr___redArg(v_head_2765_);
v___x_2773_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2773_, 0, v___x_2771_);
lean_ctor_set(v___x_2773_, 1, v___x_2772_);
v___x_2774_ = l_List_foldl___at___00List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14_spec__17_spec__21(v_x_2762_, v___x_2773_, v_tail_2766_);
return v___x_2774_;
}
}
}
else
{
lean_dec(v_x_2762_);
return v_x_2763_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14(lean_object* v_x_2777_, lean_object* v_x_2778_){
_start:
{
if (!lean_is_scalar(v_x_2777_))
{
lean_object* v_tail_2780_; 
v_tail_2780_ = lean_ctor_get(v_x_2777_, 1);
if (!lean_is_scalar(v_tail_2780_))
{
lean_object* v_head_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
lean_inc_ref(v_tail_2780_);
v_head_2783_ = lean_ctor_get(v_x_2777_, 0);
lean_inc(v_head_2783_);
lean_dec_ref_known(v_x_2777_, 2);
v___x_2784_ = l_Lean_Elab_Structural_instReprRecArgInfo_repr___redArg(v_head_2783_);
v___x_2785_ = l_List_foldl___at___00Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14_spec__17(v_x_2778_, v___x_2784_, v_tail_2780_);
return v___x_2785_;
}
else
{
lean_object* v_head_2781_; lean_object* v___x_2782_; 
lean_dec(v_x_2778_);
v_head_2781_ = lean_ctor_get(v_x_2777_, 0);
lean_inc(v_head_2781_);
lean_dec_ref_known(v_x_2777_, 2);
v___x_2782_ = l_Lean_Elab_Structural_instReprRecArgInfo_repr___redArg(v_head_2781_);
return v___x_2782_;
}
}
else
{
lean_object* v___x_2779_; 
lean_dec(v_x_2778_);
v___x_2779_ = lean_box(0);
return v___x_2779_;
}
}
}
static lean_object* _init_l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__5(void){
_start:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2794_ = ((lean_object*)(l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__0));
v___x_2795_ = lean_string_length(v___x_2794_);
return v___x_2795_;
}
}
static lean_object* _init_l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__6(void){
_start:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2796_ = lean_obj_once(&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__5, &l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__5_once, _init_l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__5);
v___x_2797_ = lean_nat_to_int(v___x_2796_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10(lean_object* v_xs_2805_){
_start:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; uint8_t v___x_2808_; 
v___x_2806_ = lean_array_get_size(v_xs_2805_);
v___x_2807_ = lean_unsigned_to_nat(0u);
v___x_2808_ = lean_nat_dec_eq(v___x_2806_, v___x_2807_);
if (v___x_2808_ == 0)
{
lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; 
v___x_2809_ = lean_array_to_list(v_xs_2805_);
v___x_2810_ = ((lean_object*)(l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__3));
v___x_2811_ = l_Std_Format_joinSep___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__14(v___x_2809_, v___x_2810_);
v___x_2812_ = lean_obj_once(&l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__6, &l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__6_once, _init_l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__6);
v___x_2813_ = ((lean_object*)(l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__7));
v___x_2814_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2814_, 0, v___x_2813_);
lean_ctor_set(v___x_2814_, 1, v___x_2811_);
v___x_2815_ = ((lean_object*)(l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__8));
v___x_2816_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2816_, 0, v___x_2814_);
lean_ctor_set(v___x_2816_, 1, v___x_2815_);
v___x_2817_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2817_, 0, v___x_2812_);
lean_ctor_set(v___x_2817_, 1, v___x_2816_);
v___x_2818_ = l_Std_Format_fill(v___x_2817_);
return v___x_2818_;
}
else
{
lean_object* v___x_2819_; 
lean_dec_ref(v_xs_2805_);
v___x_2819_ = ((lean_object*)(l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10___closed__10));
return v___x_2819_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__11(size_t v_sz_2820_, size_t v_i_2821_, lean_object* v_bs_2822_){
_start:
{
uint8_t v___x_2823_; 
v___x_2823_ = lean_usize_dec_lt(v_i_2821_, v_sz_2820_);
if (v___x_2823_ == 0)
{
return v_bs_2822_;
}
else
{
lean_object* v_v_2824_; lean_object* v___x_2825_; lean_object* v_bs_x27_2826_; lean_object* v___x_2827_; size_t v___x_2828_; size_t v___x_2829_; lean_object* v___x_2830_; 
v_v_2824_ = lean_array_uget(v_bs_2822_, v_i_2821_);
v___x_2825_ = lean_unsigned_to_nat(0u);
v_bs_x27_2826_ = lean_array_uset(v_bs_2822_, v_i_2821_, v___x_2825_);
v___x_2827_ = l_Lean_mkFVar(v_v_2824_);
v___x_2828_ = ((size_t)1ULL);
v___x_2829_ = lean_usize_add(v_i_2821_, v___x_2828_);
v___x_2830_ = lean_array_uset(v_bs_x27_2826_, v_i_2821_, v___x_2827_);
v_i_2821_ = v___x_2829_;
v_bs_2822_ = v___x_2830_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__11___boxed(lean_object* v_sz_2832_, lean_object* v_i_2833_, lean_object* v_bs_2834_){
_start:
{
size_t v_sz_boxed_2835_; size_t v_i_boxed_2836_; lean_object* v_res_2837_; 
v_sz_boxed_2835_ = lean_unbox_usize(v_sz_2832_);
lean_dec(v_sz_2832_);
v_i_boxed_2836_ = lean_unbox_usize(v_i_2833_);
lean_dec(v_i_2833_);
v_res_2837_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__11(v_sz_boxed_2835_, v_i_boxed_2836_, v_bs_2834_);
return v_res_2837_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__2(size_t v_sz_2838_, size_t v_i_2839_, lean_object* v_bs_2840_){
_start:
{
uint8_t v___x_2841_; 
v___x_2841_ = lean_usize_dec_lt(v_i_2839_, v_sz_2838_);
if (v___x_2841_ == 0)
{
return v_bs_2840_;
}
else
{
lean_object* v_v_2842_; lean_object* v_recArgPos_2843_; lean_object* v___x_2844_; lean_object* v_bs_x27_2845_; size_t v___x_2846_; size_t v___x_2847_; lean_object* v___x_2848_; 
v_v_2842_ = lean_array_uget_borrowed(v_bs_2840_, v_i_2839_);
v_recArgPos_2843_ = lean_ctor_get(v_v_2842_, 2);
lean_inc(v_recArgPos_2843_);
v___x_2844_ = lean_unsigned_to_nat(0u);
v_bs_x27_2845_ = lean_array_uset(v_bs_2840_, v_i_2839_, v___x_2844_);
v___x_2846_ = ((size_t)1ULL);
v___x_2847_ = lean_usize_add(v_i_2839_, v___x_2846_);
v___x_2848_ = lean_array_uset(v_bs_x27_2845_, v_i_2839_, v_recArgPos_2843_);
v_i_2839_ = v___x_2847_;
v_bs_2840_ = v___x_2848_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__2___boxed(lean_object* v_sz_2850_, lean_object* v_i_2851_, lean_object* v_bs_2852_){
_start:
{
size_t v_sz_boxed_2853_; size_t v_i_boxed_2854_; lean_object* v_res_2855_; 
v_sz_boxed_2853_ = lean_unbox_usize(v_sz_2850_);
lean_dec(v_sz_2850_);
v_i_boxed_2854_ = lean_unbox_usize(v_i_2851_);
lean_dec(v_i_2851_);
v_res_2855_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__2(v_sz_boxed_2853_, v_i_boxed_2854_, v_bs_2852_);
return v_res_2855_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___redArg(lean_object* v_fst_2856_, size_t v_sz_2857_, size_t v_i_2858_, lean_object* v_bs_2859_){
_start:
{
uint8_t v___x_2860_; 
v___x_2860_ = lean_usize_dec_lt(v_i_2858_, v_sz_2857_);
if (v___x_2860_ == 0)
{
return v_bs_2859_;
}
else
{
lean_object* v_v_2861_; lean_object* v_fnName_2862_; lean_object* v_recArgPos_2863_; lean_object* v_indicesPos_2864_; lean_object* v_indGroupInst_2865_; lean_object* v_indIdx_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2883_; 
v_v_2861_ = lean_array_uget(v_bs_2859_, v_i_2858_);
v_fnName_2862_ = lean_ctor_get(v_v_2861_, 0);
v_recArgPos_2863_ = lean_ctor_get(v_v_2861_, 2);
v_indicesPos_2864_ = lean_ctor_get(v_v_2861_, 3);
v_indGroupInst_2865_ = lean_ctor_get(v_v_2861_, 4);
v_indIdx_2866_ = lean_ctor_get(v_v_2861_, 5);
v_isSharedCheck_2883_ = !lean_is_exclusive(v_v_2861_);
if (v_isSharedCheck_2883_ == 0)
{
lean_object* v_unused_2884_; 
v_unused_2884_ = lean_ctor_get(v_v_2861_, 1);
lean_dec(v_unused_2884_);
v___x_2868_ = v_v_2861_;
v_isShared_2869_ = v_isSharedCheck_2883_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_indIdx_2866_);
lean_inc(v_indGroupInst_2865_);
lean_inc(v_indicesPos_2864_);
lean_inc(v_recArgPos_2863_);
lean_inc(v_fnName_2862_);
lean_dec(v_v_2861_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2883_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
lean_object* v_perms_2870_; lean_object* v___x_2871_; lean_object* v_bs_x27_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2877_; 
v_perms_2870_ = lean_ctor_get(v_fst_2856_, 1);
v___x_2871_ = lean_unsigned_to_nat(0u);
v_bs_x27_2872_ = lean_array_uset(v_bs_2859_, v_i_2858_, v___x_2871_);
v___x_2873_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0);
v___x_2874_ = lean_usize_to_nat(v_i_2858_);
v___x_2875_ = lean_array_get_borrowed(v___x_2873_, v_perms_2870_, v___x_2874_);
lean_dec(v___x_2874_);
lean_inc(v___x_2875_);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 1, v___x_2875_);
v___x_2877_ = v___x_2868_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_fnName_2862_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v___x_2875_);
lean_ctor_set(v_reuseFailAlloc_2882_, 2, v_recArgPos_2863_);
lean_ctor_set(v_reuseFailAlloc_2882_, 3, v_indicesPos_2864_);
lean_ctor_set(v_reuseFailAlloc_2882_, 4, v_indGroupInst_2865_);
lean_ctor_set(v_reuseFailAlloc_2882_, 5, v_indIdx_2866_);
v___x_2877_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
size_t v___x_2878_; size_t v___x_2879_; lean_object* v___x_2880_; 
v___x_2878_ = ((size_t)1ULL);
v___x_2879_ = lean_usize_add(v_i_2858_, v___x_2878_);
v___x_2880_ = lean_array_uset(v_bs_x27_2872_, v_i_2858_, v___x_2877_);
v_i_2858_ = v___x_2879_;
v_bs_2859_ = v___x_2880_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___redArg___boxed(lean_object* v_fst_2885_, lean_object* v_sz_2886_, lean_object* v_i_2887_, lean_object* v_bs_2888_){
_start:
{
size_t v_sz_boxed_2889_; size_t v_i_boxed_2890_; lean_object* v_res_2891_; 
v_sz_boxed_2889_ = lean_unbox_usize(v_sz_2886_);
lean_dec(v_sz_2886_);
v_i_boxed_2890_ = lean_unbox_usize(v_i_2887_);
lean_dec(v_i_2887_);
v_res_2891_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___redArg(v_fst_2885_, v_sz_boxed_2889_, v_i_boxed_2890_, v_bs_2888_);
lean_dec_ref(v_fst_2885_);
return v_res_2891_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1(void){
_start:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; 
v___x_2893_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__0));
v___x_2894_ = l_Lean_stringToMessageData(v___x_2893_);
return v___x_2894_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__3(void){
_start:
{
lean_object* v___x_2896_; lean_object* v___x_2897_; 
v___x_2896_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__2));
v___x_2897_ = l_Lean_stringToMessageData(v___x_2896_);
return v___x_2897_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5(void){
_start:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; 
v___x_2899_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__4));
v___x_2900_ = l_Lean_stringToMessageData(v___x_2899_);
return v___x_2900_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6(lean_object* v_a_2901_, lean_object* v_as_2902_, size_t v_sz_2903_, size_t v_i_2904_, lean_object* v_b_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
lean_object* v_a_2912_; uint8_t v___x_2917_; 
v___x_2917_ = lean_usize_dec_lt(v_i_2904_, v_sz_2903_);
if (v___x_2917_ == 0)
{
uint8_t v_tag_2918_; 
lean_dec_ref(v_a_2901_);
v_tag_2918_ = 0;
struct lean_results_1 _res = {v_b_2905_, v_tag_2918_};
return _res;
}
else
{
lean_object* v___x_2919_; lean_object* v_a_2920_; lean_object* v___y_2921_; uint8_t v___y_2922_; 
v___x_2919_ = lean_box(0);
v_a_2920_ = lean_array_uget_borrowed(v_as_2902_, v_i_2904_);
lean_inc(v_a_2920_);
lean_inc_ref(v_a_2901_);
{
struct lean_results_1 _res = l_Lean_exprDependsOn___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__5___redArg(v_a_2901_, v_a_2920_, v___y_2907_);
v___y_2921_ = _res.v0;
v___y_2922_ = _res.v1;
}
if (v___y_2922_ == 0)
{
uint8_t v___x_2923_; 
v___x_2923_ = lean_unbox(v___y_2921_);
lean_dec(v___y_2921_);
if (v___x_2923_ == 0)
{
v_a_2912_ = v___x_2919_;
goto v___jp_2911_;
}
else
{
uint8_t v___x_2924_; 
v___x_2924_ = l_Lean_Expr_isFVarOf(v_a_2901_, v_a_2920_);
if (v___x_2924_ == 0)
{
lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; lean_object* v___y_2935_; uint8_t v___y_2936_; 
v___x_2925_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1);
lean_inc_ref(v_a_2901_);
v___x_2926_ = l_Lean_indentExpr(v_a_2901_);
v___x_2927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2925_);
lean_ctor_set(v___x_2927_, 1, v___x_2926_);
v___x_2928_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__3);
v___x_2929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2929_, 0, v___x_2927_);
lean_ctor_set(v___x_2929_, 1, v___x_2928_);
lean_inc(v_a_2920_);
v___x_2930_ = l_Lean_mkFVar(v_a_2920_);
v___x_2931_ = l_Lean_indentExpr(v___x_2930_);
v___x_2932_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2932_, 0, v___x_2929_);
lean_ctor_set(v___x_2932_, 1, v___x_2931_);
v___x_2933_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5);
v___x_2934_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2934_, 0, v___x_2932_);
lean_ctor_set(v___x_2934_, 1, v___x_2933_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg(v___x_2934_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
v___y_2935_ = _res.v0;
v___y_2936_ = _res.v1;
}
if (v___y_2936_ == 0)
{
lean_dec(v___y_2935_);
v_a_2912_ = v___x_2919_;
goto v___jp_2911_;
}
else
{
lean_dec_ref(v_a_2901_);
struct lean_results_1 _res = {v___y_2935_, v___y_2936_};
return _res;
}
}
else
{
lean_object* v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___y_2942_; uint8_t v___y_2943_; 
v___x_2937_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__1);
lean_inc_ref(v_a_2901_);
v___x_2938_ = l_Lean_indentExpr(v_a_2901_);
v___x_2939_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2937_);
lean_ctor_set(v___x_2939_, 1, v___x_2938_);
v___x_2940_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___closed__5);
v___x_2941_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2941_, 0, v___x_2939_);
lean_ctor_set(v___x_2941_, 1, v___x_2940_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__4_spec__4___redArg(v___x_2941_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
v___y_2942_ = _res.v0;
v___y_2943_ = _res.v1;
}
if (v___y_2943_ == 0)
{
lean_dec(v___y_2942_);
v_a_2912_ = v___x_2919_;
goto v___jp_2911_;
}
else
{
lean_dec_ref(v_a_2901_);
struct lean_results_1 _res = {v___y_2942_, v___y_2943_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2944_; 
lean_dec_ref(v_a_2901_);
v_tag_2944_ = 1;
struct lean_results_1 _res = {v___y_2921_, v_tag_2944_};
return _res;
}
}
v___jp_2911_:
{
size_t v___x_2913_; size_t v___x_2914_; 
v___x_2913_ = ((size_t)1ULL);
v___x_2914_ = lean_usize_add(v_i_2904_, v___x_2913_);
v_i_2904_ = v___x_2914_;
v_b_2905_ = v_a_2912_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6___boxed(lean_object* v_a_2945_, lean_object* v_as_2946_, lean_object* v_sz_2947_, lean_object* v_i_2948_, lean_object* v_b_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_){
_start:
{
size_t v_sz_boxed_2955_; size_t v_i_boxed_2956_; lean_object* v_res_2957_; 
v_sz_boxed_2955_ = lean_unbox_usize(v_sz_2947_);
lean_dec(v_sz_2947_);
v_i_boxed_2956_ = lean_unbox_usize(v_i_2948_);
lean_dec(v_i_2948_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6(v_a_2945_, v_as_2946_, v_sz_boxed_2955_, v_i_boxed_2956_, v_b_2949_, v___y_2950_, v___y_2951_, v___y_2952_, v___y_2953_);
v_res_2957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2957_, 0, _res.v0);
}
lean_dec(v___y_2953_);
lean_dec_ref(v___y_2952_);
lean_dec(v___y_2951_);
lean_dec_ref(v___y_2950_);
lean_dec_ref(v_as_2946_);
return v_res_2957_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__7(lean_object* v_snd_2958_, lean_object* v_as_2959_, size_t v_sz_2960_, size_t v_i_2961_, lean_object* v_b_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_){
_start:
{
uint8_t v___x_2968_; 
v___x_2968_ = lean_usize_dec_lt(v_i_2961_, v_sz_2960_);
if (v___x_2968_ == 0)
{
uint8_t v_tag_2969_; 
v_tag_2969_ = 0;
struct lean_results_1 _res = {v_b_2962_, v_tag_2969_};
return _res;
}
else
{
lean_object* v___x_2970_; lean_object* v_a_2971_; size_t v_sz_2972_; size_t v___x_2973_; lean_object* v___y_2974_; uint8_t v___y_2975_; 
v___x_2970_ = lean_box(0);
v_a_2971_ = lean_array_uget_borrowed(v_as_2959_, v_i_2961_);
v_sz_2972_ = lean_array_size(v_snd_2958_);
v___x_2973_ = ((size_t)0ULL);
lean_inc(v_a_2971_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__6(v_a_2971_, v_snd_2958_, v_sz_2972_, v___x_2973_, v___x_2970_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_);
v___y_2974_ = _res.v0;
v___y_2975_ = _res.v1;
}
if (v___y_2975_ == 0)
{
size_t v___x_2976_; size_t v___x_2977_; 
lean_dec(v___y_2974_);
v___x_2976_ = ((size_t)1ULL);
v___x_2977_ = lean_usize_add(v_i_2961_, v___x_2976_);
v_i_2961_ = v___x_2977_;
v_b_2962_ = v___x_2970_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2974_, v___y_2975_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__7___boxed(lean_object* v_snd_2980_, lean_object* v_as_2981_, lean_object* v_sz_2982_, lean_object* v_i_2983_, lean_object* v_b_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_){
_start:
{
size_t v_sz_boxed_2990_; size_t v_i_boxed_2991_; lean_object* v_res_2992_; 
v_sz_boxed_2990_ = lean_unbox_usize(v_sz_2982_);
lean_dec(v_sz_2982_);
v_i_boxed_2991_ = lean_unbox_usize(v_i_2983_);
lean_dec(v_i_2983_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__7(v_snd_2980_, v_as_2981_, v_sz_boxed_2990_, v_i_boxed_2991_, v_b_2984_, v___y_2985_, v___y_2986_, v___y_2987_, v___y_2988_);
v_res_2992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2992_, 0, _res.v0);
}
lean_dec(v___y_2988_);
lean_dec_ref(v___y_2987_);
lean_dec(v___y_2986_);
lean_dec_ref(v___y_2985_);
lean_dec_ref(v_as_2981_);
lean_dec_ref(v_snd_2980_);
return v_res_2992_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__8(lean_object* v_snd_2993_, lean_object* v_as_2994_, size_t v_sz_2995_, size_t v_i_2996_, lean_object* v_b_2997_, lean_object* v___y_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_){
_start:
{
uint8_t v___x_3003_; 
v___x_3003_ = lean_usize_dec_lt(v_i_2996_, v_sz_2995_);
if (v___x_3003_ == 0)
{
uint8_t v_tag_3004_; 
v_tag_3004_ = 0;
struct lean_results_1 _res = {v_b_2997_, v_tag_3004_};
return _res;
}
else
{
lean_object* v_a_3005_; lean_object* v_indGroupInst_3006_; lean_object* v_params_3007_; lean_object* v___x_3008_; size_t v_sz_3009_; size_t v___x_3010_; lean_object* v___y_3011_; uint8_t v___y_3012_; 
v_a_3005_ = lean_array_uget_borrowed(v_as_2994_, v_i_2996_);
v_indGroupInst_3006_ = lean_ctor_get(v_a_3005_, 4);
v_params_3007_ = lean_ctor_get(v_indGroupInst_3006_, 2);
v___x_3008_ = lean_box(0);
v_sz_3009_ = lean_array_size(v_params_3007_);
v___x_3010_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__7(v_snd_2993_, v_params_3007_, v_sz_3009_, v___x_3010_, v___x_3008_, v___y_2998_, v___y_2999_, v___y_3000_, v___y_3001_);
v___y_3011_ = _res.v0;
v___y_3012_ = _res.v1;
}
if (v___y_3012_ == 0)
{
size_t v___x_3013_; size_t v___x_3014_; 
lean_dec(v___y_3011_);
v___x_3013_ = ((size_t)1ULL);
v___x_3014_ = lean_usize_add(v_i_2996_, v___x_3013_);
v_i_2996_ = v___x_3014_;
v_b_2997_ = v___x_3008_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3011_, v___y_3012_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__8___boxed(lean_object* v_snd_3017_, lean_object* v_as_3018_, lean_object* v_sz_3019_, lean_object* v_i_3020_, lean_object* v_b_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_){
_start:
{
size_t v_sz_boxed_3027_; size_t v_i_boxed_3028_; lean_object* v_res_3029_; 
v_sz_boxed_3027_ = lean_unbox_usize(v_sz_3019_);
lean_dec(v_sz_3019_);
v_i_boxed_3028_ = lean_unbox_usize(v_i_3020_);
lean_dec(v_i_3020_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__8(v_snd_3017_, v_as_3018_, v_sz_boxed_3027_, v_i_boxed_3028_, v_b_3021_, v___y_3022_, v___y_3023_, v___y_3024_, v___y_3025_);
v_res_3029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3029_, 0, _res.v0);
}
lean_dec(v___y_3025_);
lean_dec_ref(v___y_3024_);
lean_dec(v___y_3023_);
lean_dec_ref(v___y_3022_);
lean_dec_ref(v_as_3018_);
lean_dec_ref(v_snd_3017_);
return v_res_3029_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
v___x_3030_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5));
v___x_3031_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1___closed__1));
v___x_3032_ = l_Lean_Name_append(v___x_3031_, v___x_3030_);
return v___x_3032_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__2(void){
_start:
{
lean_object* v___x_3034_; lean_object* v___x_3035_; 
v___x_3034_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__1));
v___x_3035_ = l_Lean_stringToMessageData(v___x_3034_);
return v___x_3035_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__4(void){
_start:
{
lean_object* v___x_3037_; lean_object* v___x_3038_; 
v___x_3037_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__3));
v___x_3038_ = l_Lean_stringToMessageData(v___x_3037_);
return v___x_3038_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__6(void){
_start:
{
lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3040_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__5));
v___x_3041_ = l_Lean_stringToMessageData(v___x_3040_);
return v___x_3041_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__8(void){
_start:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; 
v___x_3043_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__7));
v___x_3044_ = l_Lean_stringToMessageData(v___x_3043_);
return v___x_3044_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__10(void){
_start:
{
lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3046_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__9));
v___x_3047_ = l_Lean_stringToMessageData(v___x_3046_);
return v___x_3047_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0(size_t v___x_3048_, lean_object* v_a_3049_, lean_object* v_xs_3050_, lean_object* v_a_3051_, lean_object* v_recArgInfos_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_){
_start:
{
lean_object* v___y_3059_; lean_object* v___y_3060_; lean_object* v___y_3061_; lean_object* v___y_3062_; lean_object* v___y_3063_; lean_object* v___y_3064_; lean_object* v___y_3065_; size_t v_sz_3073_; lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3079_; lean_object* v___y_3080_; lean_object* v___y_3081_; lean_object* v___y_3082_; lean_object* v___y_3083_; lean_object* v___y_3149_; uint8_t v___y_3150_; uint8_t v___x_3151_; 
v_sz_3073_ = lean_array_size(v_recArgInfos_3052_);
lean_inc_ref(v_recArgInfos_3052_);
v___x_3074_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__2(v_sz_3073_, v___x_3048_, v_recArgInfos_3052_);
v___x_3075_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___closed__5));
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1(v___x_3075_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_);
v___y_3149_ = _res.v0;
v___y_3150_ = _res.v1;
}
v___x_3151_ = lean_unbox(v___y_3149_);
lean_dec(v___y_3149_);
if (v___x_3151_ == 0)
{
goto v___jp_3097_;
}
else
{
lean_object* v___x_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3157_; lean_object* v___y_3158_; uint8_t v___y_3159_; 
v___x_3152_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__10, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__10_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__10);
lean_inc_ref(v___x_3074_);
v___x_3153_ = lean_array_to_list(v___x_3074_);
v___x_3154_ = lean_box(0);
v___x_3155_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__0(v___x_3153_, v___x_3154_);
v___x_3156_ = l_Lean_MessageData_ofList(v___x_3155_);
v___x_3157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3157_, 0, v___x_3152_);
lean_ctor_set(v___x_3157_, 1, v___x_3156_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v___x_3075_, v___x_3157_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_);
v___y_3158_ = _res.v0;
v___y_3159_ = _res.v1;
}
if (v___y_3159_ == 0)
{
lean_dec(v___y_3158_);
goto v___jp_3097_;
}
else
{
uint8_t v_tag_3160_; 
lean_dec_ref(v___x_3074_);
lean_dec_ref(v_recArgInfos_3052_);
lean_dec_ref(v_a_3051_);
lean_dec_ref(v_xs_3050_);
lean_dec_ref(v_a_3049_);
v_tag_3160_ = 1;
struct lean_results_1 _res = {v___y_3158_, v_tag_3160_};
return _res;
}
}
v___jp_3058_:
{
lean_object* v___x_3066_; size_t v_sz_3067_; lean_object* v___y_3068_; uint8_t v___y_3069_; 
v___x_3066_ = lean_box(0);
v_sz_3067_ = lean_array_size(v___y_3060_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__8(v___y_3061_, v___y_3060_, v_sz_3067_, v___x_3048_, v___x_3066_, v___y_3062_, v___y_3063_, v___y_3064_, v___y_3065_);
v___y_3068_ = _res.v0;
v___y_3069_ = _res.v1;
}
lean_dec_ref(v___y_3060_);
if (v___y_3069_ == 0)
{
lean_object* v___y_3070_; uint8_t v___y_3071_; 
lean_dec(v___y_3068_);
{
struct lean_results_1 _res = l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg(v___y_3061_, v___y_3059_, v___y_3062_, v___y_3063_, v___y_3064_, v___y_3065_);
v___y_3070_ = _res.v0;
v___y_3071_ = _res.v1;
}
lean_dec_ref(v___y_3061_);
struct lean_results_1 _res = {v___y_3070_, v___y_3071_};
return _res;
}
else
{
uint8_t v_tag_3072_; 
lean_dec_ref(v___y_3061_);
lean_dec_ref(v___y_3059_);
v_tag_3072_ = 1;
struct lean_results_1 _res = {v___y_3068_, v_tag_3072_};
return _res;
}
}
v___jp_3076_:
{
lean_object* v_toCold_3084_; lean_object* v_options_3085_; uint8_t v_hasTrace_3086_; 
v_toCold_3084_ = lean_ctor_get(v___y_3082_, 0);
v_options_3085_ = lean_ctor_get(v_toCold_3084_, 2);
v_hasTrace_3086_ = lean_ctor_get_uint8(v_options_3085_, sizeof(void*)*1);
if (v_hasTrace_3086_ == 0)
{
v___y_3059_ = v___y_3077_;
v___y_3060_ = v___y_3078_;
v___y_3061_ = v___y_3079_;
v___y_3062_ = v___y_3080_;
v___y_3063_ = v___y_3081_;
v___y_3064_ = v___y_3082_;
v___y_3065_ = v___y_3083_;
goto v___jp_3058_;
}
else
{
lean_object* v_inheritedTraceOptions_3087_; lean_object* v___x_3088_; uint8_t v___x_3089_; 
v_inheritedTraceOptions_3087_ = lean_ctor_get(v_toCold_3084_, 11);
v___x_3088_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__0, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__0_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__0);
v___x_3089_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3087_, v_options_3085_, v___x_3088_);
if (v___x_3089_ == 0)
{
v___y_3059_ = v___y_3077_;
v___y_3060_ = v___y_3078_;
v___y_3061_ = v___y_3079_;
v___y_3062_ = v___y_3080_;
v___y_3063_ = v___y_3081_;
v___y_3064_ = v___y_3082_;
v___y_3065_ = v___y_3083_;
goto v___jp_3058_;
}
else
{
lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___y_3094_; uint8_t v___y_3095_; 
v___x_3090_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__2, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__2_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__2);
lean_inc_ref(v___y_3078_);
v___x_3091_ = l_Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10(v___y_3078_);
v___x_3092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3092_, 0, v___x_3091_);
v___x_3093_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3093_, 0, v___x_3090_);
lean_ctor_set(v___x_3093_, 1, v___x_3092_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v___x_3075_, v___x_3093_, v___y_3080_, v___y_3081_, v___y_3082_, v___y_3083_);
v___y_3094_ = _res.v0;
v___y_3095_ = _res.v1;
}
if (v___y_3095_ == 0)
{
lean_dec(v___y_3094_);
v___y_3059_ = v___y_3077_;
v___y_3060_ = v___y_3078_;
v___y_3061_ = v___y_3079_;
v___y_3062_ = v___y_3080_;
v___y_3063_ = v___y_3081_;
v___y_3064_ = v___y_3082_;
v___y_3065_ = v___y_3083_;
goto v___jp_3058_;
}
else
{
uint8_t v_tag_3096_; 
lean_dec_ref(v___y_3079_);
lean_dec_ref(v___y_3078_);
lean_dec_ref(v___y_3077_);
v_tag_3096_ = 1;
struct lean_results_1 _res = {v___y_3094_, v_tag_3096_};
return _res;
}
}
}
}
v___jp_3097_:
{
lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v_snd_3100_; lean_object* v_fst_3101_; lean_object* v___x_3103_; uint8_t v_isShared_3104_; uint8_t v_isSharedCheck_3148_; 
lean_inc_ref(v_recArgInfos_3052_);
v___x_3098_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__3(v_sz_3073_, v___x_3048_, v_recArgInfos_3052_);
lean_inc_ref(v_xs_3050_);
v___x_3099_ = l_Lean_Elab_FixedParamPerms_erase(v_a_3049_, v_xs_3050_, v___x_3098_);
v_snd_3100_ = lean_ctor_get(v___x_3099_, 1);
v_fst_3101_ = lean_ctor_get(v___x_3099_, 0);
v_isSharedCheck_3148_ = !lean_is_exclusive(v___x_3099_);
if (v_isSharedCheck_3148_ == 0)
{
v___x_3103_ = v___x_3099_;
v_isShared_3104_ = v_isSharedCheck_3148_;
goto v_resetjp_3102_;
}
else
{
lean_inc(v_snd_3100_);
lean_inc(v_fst_3101_);
lean_dec(v___x_3099_);
v___x_3103_ = lean_box(0);
v_isShared_3104_ = v_isSharedCheck_3148_;
goto v_resetjp_3102_;
}
v_resetjp_3102_:
{
lean_object* v_fst_3105_; lean_object* v_snd_3106_; lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3147_; 
v_fst_3105_ = lean_ctor_get(v_snd_3100_, 0);
v_snd_3106_ = lean_ctor_get(v_snd_3100_, 1);
v_isSharedCheck_3147_ = !lean_is_exclusive(v_snd_3100_);
if (v_isSharedCheck_3147_ == 0)
{
v___x_3108_ = v_snd_3100_;
v_isShared_3109_ = v_isSharedCheck_3147_;
goto v_resetjp_3107_;
}
else
{
lean_inc(v_snd_3106_);
lean_inc(v_fst_3105_);
lean_dec(v_snd_3100_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3147_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v___x_3110_; lean_object* v___f_3111_; lean_object* v___x_3112_; lean_object* v___x_3113_; uint8_t v___x_3114_; 
v___x_3110_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___redArg(v_fst_3101_, v_sz_3073_, v___x_3048_, v_recArgInfos_3052_);
lean_inc_ref(v___x_3110_);
lean_inc(v_fst_3105_);
v___f_3111_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__1___boxed), 10, 5);
lean_closure_set(v___f_3111_, 0, v_a_3051_);
lean_closure_set(v___f_3111_, 1, v_fst_3101_);
lean_closure_set(v___f_3111_, 2, v_fst_3105_);
lean_closure_set(v___f_3111_, 3, v___x_3110_);
lean_closure_set(v___f_3111_, 4, v___x_3074_);
v___x_3112_ = lean_array_get_size(v_fst_3105_);
v___x_3113_ = lean_array_get_size(v_xs_3050_);
v___x_3114_ = lean_nat_dec_eq(v___x_3112_, v___x_3113_);
if (v___x_3114_ == 0)
{
lean_object* v___y_3115_; uint8_t v___y_3116_; uint8_t v___x_3117_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion___lam__1(v___x_3075_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_);
v___y_3115_ = _res.v0;
v___y_3116_ = _res.v1;
}
v___x_3117_ = lean_unbox(v___y_3115_);
lean_dec(v___y_3115_);
if (v___x_3117_ == 0)
{
lean_del_object(v___x_3108_);
lean_dec(v_fst_3105_);
lean_del_object(v___x_3103_);
lean_dec_ref(v_xs_3050_);
v___y_3077_ = v___f_3111_;
v___y_3078_ = v___x_3110_;
v___y_3079_ = v_snd_3106_;
v___y_3080_ = v___y_3053_;
v___y_3081_ = v___y_3054_;
v___y_3082_ = v___y_3055_;
v___y_3083_ = v___y_3056_;
goto v___jp_3076_;
}
else
{
lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3124_; 
v___x_3118_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__4, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__4);
v___x_3119_ = lean_array_to_list(v_xs_3050_);
v___x_3120_ = lean_box(0);
v___x_3121_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(v___x_3119_, v___x_3120_);
v___x_3122_ = l_Lean_MessageData_ofList(v___x_3121_);
if (v_isShared_3109_ == 0)
{
lean_ctor_set_tag(v___x_3108_, 8);
lean_ctor_set(v___x_3108_, 1, v___x_3122_);
lean_ctor_set(v___x_3108_, 0, v___x_3118_);
v___x_3124_ = v___x_3108_;
goto v_reusejp_3123_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v___x_3118_);
lean_ctor_set(v_reuseFailAlloc_3144_, 1, v___x_3122_);
v___x_3124_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3123_;
}
v_reusejp_3123_:
{
lean_object* v___x_3125_; lean_object* v___x_3127_; 
v___x_3125_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__6, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__6_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__6);
if (v_isShared_3104_ == 0)
{
lean_ctor_set_tag(v___x_3103_, 8);
lean_ctor_set(v___x_3103_, 1, v___x_3125_);
lean_ctor_set(v___x_3103_, 0, v___x_3124_);
v___x_3127_ = v___x_3103_;
goto v_reusejp_3126_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v___x_3124_);
lean_ctor_set(v_reuseFailAlloc_3143_, 1, v___x_3125_);
v___x_3127_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3126_;
}
v_reusejp_3126_:
{
lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; size_t v_sz_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___y_3140_; uint8_t v___y_3141_; 
v___x_3128_ = lean_array_to_list(v_fst_3105_);
v___x_3129_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(v___x_3128_, v___x_3120_);
v___x_3130_ = l_Lean_MessageData_ofList(v___x_3129_);
v___x_3131_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3127_);
lean_ctor_set(v___x_3131_, 1, v___x_3130_);
v___x_3132_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__8, &l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__8_once, _init_l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___closed__8);
v___x_3133_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3133_, 0, v___x_3131_);
lean_ctor_set(v___x_3133_, 1, v___x_3132_);
v_sz_3134_ = lean_array_size(v_snd_3106_);
lean_inc(v_snd_3106_);
v___x_3135_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__11(v_sz_3134_, v___x_3048_, v_snd_3106_);
v___x_3136_ = lean_array_to_list(v___x_3135_);
v___x_3137_ = l_List_mapTR_loop___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__10(v___x_3136_, v___x_3120_);
v___x_3138_ = l_Lean_MessageData_ofList(v___x_3137_);
v___x_3139_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3139_, 0, v___x_3133_);
lean_ctor_set(v___x_3139_, 1, v___x_3138_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__11(v___x_3075_, v___x_3139_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_);
v___y_3140_ = _res.v0;
v___y_3141_ = _res.v1;
}
if (v___y_3141_ == 0)
{
lean_dec(v___y_3140_);
v___y_3077_ = v___f_3111_;
v___y_3078_ = v___x_3110_;
v___y_3079_ = v_snd_3106_;
v___y_3080_ = v___y_3053_;
v___y_3081_ = v___y_3054_;
v___y_3082_ = v___y_3055_;
v___y_3083_ = v___y_3056_;
goto v___jp_3076_;
}
else
{
uint8_t v_tag_3142_; 
lean_dec_ref(v___f_3111_);
lean_dec_ref(v___x_3110_);
lean_dec(v_snd_3106_);
v_tag_3142_ = 1;
struct lean_results_1 _res = {v___y_3140_, v_tag_3142_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_3145_; uint8_t v___y_3146_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3108_);
lean_dec(v_fst_3105_);
lean_del_object(v___x_3103_);
lean_dec_ref(v_xs_3050_);
{
struct lean_results_1 _res = l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg(v_snd_3106_, v___f_3111_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_);
v___y_3145_ = _res.v0;
v___y_3146_ = _res.v1;
}
lean_dec(v_snd_3106_);
struct lean_results_1 _res = {v___y_3145_, v___y_3146_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___boxed(lean_object* v___x_3161_, lean_object* v_a_3162_, lean_object* v_xs_3163_, lean_object* v_a_3164_, lean_object* v_recArgInfos_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_){
_start:
{
size_t v___x_11364__boxed_3171_; lean_object* v_res_3172_; 
v___x_11364__boxed_3171_ = lean_unbox_usize(v___x_3161_);
lean_dec(v___x_3161_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0(v___x_11364__boxed_3171_, v_a_3162_, v_xs_3163_, v_a_3164_, v_recArgInfos_3165_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_);
v_res_3172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3172_, 0, _res.v0);
}
lean_dec(v___y_3169_);
lean_dec_ref(v___y_3168_);
lean_dec(v___y_3167_);
lean_dec_ref(v___y_3166_);
return v_res_3172_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___redArg(lean_object* v___x_3173_, lean_object* v_xs_3174_, size_t v_sz_3175_, size_t v_i_3176_, lean_object* v_bs_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_){
_start:
{
uint8_t v___x_3183_; 
v___x_3183_ = lean_usize_dec_lt(v_i_3176_, v_sz_3175_);
if (v___x_3183_ == 0)
{
uint8_t v_tag_3184_; 
lean_dec_ref(v_xs_3174_);
v_tag_3184_ = 0;
struct lean_results_1 _res = {v_bs_3177_, v_tag_3184_};
return _res;
}
else
{
lean_object* v_v_3185_; lean_object* v_value_3186_; lean_object* v___x_3187_; lean_object* v_bs_x27_3188_; lean_object* v___x_3189_; lean_object* v___x_3190_; lean_object* v___x_3191_; lean_object* v___y_3192_; uint8_t v___y_3193_; 
v_v_3185_ = lean_array_uget_borrowed(v_bs_3177_, v_i_3176_);
v_value_3186_ = lean_ctor_get(v_v_3185_, 7);
lean_inc_ref(v_value_3186_);
v___x_3187_ = lean_unsigned_to_nat(0u);
v_bs_x27_3188_ = lean_array_uset(v_bs_3177_, v_i_3176_, v___x_3187_);
v___x_3189_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0);
v___x_3190_ = lean_usize_to_nat(v_i_3176_);
v___x_3191_ = lean_array_get_borrowed(v___x_3189_, v___x_3173_, v___x_3190_);
lean_dec(v___x_3190_);
lean_inc_ref(v_xs_3174_);
lean_inc(v___x_3191_);
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateLambda(v___x_3191_, v_value_3186_, v_xs_3174_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_);
v___y_3192_ = _res.v0;
v___y_3193_ = _res.v1;
}
if (v___y_3193_ == 0)
{
size_t v___x_3194_; size_t v___x_3195_; lean_object* v___x_3196_; 
v___x_3194_ = ((size_t)1ULL);
v___x_3195_ = lean_usize_add(v_i_3176_, v___x_3194_);
v___x_3196_ = lean_array_uset(v_bs_x27_3188_, v_i_3176_, v___y_3192_);
v_i_3176_ = v___x_3195_;
v_bs_3177_ = v___x_3196_;
goto _start;
}
else
{
uint8_t v_tag_3199_; 
lean_dec_ref(v_bs_x27_3188_);
lean_dec_ref(v_xs_3174_);
v_tag_3199_ = 1;
struct lean_results_1 _res = {v___y_3192_, v_tag_3199_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___redArg___boxed(lean_object* v___x_3200_, lean_object* v_xs_3201_, lean_object* v_sz_3202_, lean_object* v_i_3203_, lean_object* v_bs_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_){
_start:
{
size_t v_sz_boxed_3210_; size_t v_i_boxed_3211_; lean_object* v_res_3212_; 
v_sz_boxed_3210_ = lean_unbox_usize(v_sz_3202_);
lean_dec(v_sz_3202_);
v_i_boxed_3211_ = lean_unbox_usize(v_i_3203_);
lean_dec(v_i_3203_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___redArg(v___x_3200_, v_xs_3201_, v_sz_boxed_3210_, v_i_boxed_3211_, v_bs_3204_, v___y_3205_, v___y_3206_, v___y_3207_, v___y_3208_);
v_res_3212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3212_, 0, _res.v0);
}
lean_dec(v___y_3208_);
lean_dec_ref(v___y_3207_);
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
lean_dec_ref(v___x_3200_);
return v_res_3212_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__2(size_t v___x_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_perms_3216_, lean_object* v_fnNames_3217_, lean_object* v_termMeasure_x3fs_3218_, lean_object* v_xs_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_){
_start:
{
lean_object* v___x_3225_; lean_object* v___f_3226_; size_t v_sz_3227_; lean_object* v___y_3228_; uint8_t v___y_3229_; 
v___x_3225_ = lean_box_usize(v___x_3213_);
lean_inc_ref_n(v_a_3215_, 2);
lean_inc_ref_n(v_xs_3219_, 2);
lean_inc_ref(v_a_3214_);
v___f_3226_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__0___boxed), 10, 4);
lean_closure_set(v___f_3226_, 0, v___x_3225_);
lean_closure_set(v___f_3226_, 1, v_a_3214_);
lean_closure_set(v___f_3226_, 2, v_xs_3219_);
lean_closure_set(v___f_3226_, 3, v_a_3215_);
v_sz_3227_ = lean_array_size(v_a_3215_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___redArg(v_perms_3216_, v_xs_3219_, v_sz_3227_, v___x_3213_, v_a_3215_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3228_ = _res.v0;
v___y_3229_ = _res.v1;
}
if (v___y_3229_ == 0)
{
lean_object* v___x_3230_; lean_object* v___y_3231_; uint8_t v___y_3232_; 
lean_inc(v___y_3228_);
lean_inc_ref(v_xs_3219_);
lean_inc_ref(v_fnNames_3217_);
v___x_3230_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_findRecArgCandidates___boxed), 10, 5);
lean_closure_set(v___x_3230_, 0, v_fnNames_3217_);
lean_closure_set(v___x_3230_, 1, v_a_3214_);
lean_closure_set(v___x_3230_, 2, v_xs_3219_);
lean_closure_set(v___x_3230_, 3, v___y_3228_);
lean_closure_set(v___x_3230_, 4, v_termMeasure_x3fs_3218_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(v_a_3215_, v___x_3230_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3231_ = _res.v0;
v___y_3232_ = _res.v1;
}
if (v___y_3232_ == 0)
{
lean_object* v___y_3233_; uint8_t v___y_3234_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_tryCandidates___redArg(v_fnNames_3217_, v_xs_3219_, v___y_3228_, v___y_3231_, v___f_3226_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3233_ = _res.v0;
v___y_3234_ = _res.v1;
}
lean_dec_ref(v_fnNames_3217_);
struct lean_results_1 _res = {v___y_3233_, v___y_3234_};
return _res;
}
else
{
uint8_t v_tag_3235_; 
lean_dec(v___y_3228_);
lean_dec_ref(v___f_3226_);
lean_dec_ref(v_xs_3219_);
lean_dec_ref(v_fnNames_3217_);
v_tag_3235_ = 1;
struct lean_results_1 _res = {v___y_3231_, v_tag_3235_};
return _res;
}
}
else
{
uint8_t v_tag_3236_; 
lean_dec_ref(v___f_3226_);
lean_dec_ref(v_xs_3219_);
lean_dec_ref(v_termMeasure_x3fs_3218_);
lean_dec_ref(v_fnNames_3217_);
lean_dec_ref(v_a_3215_);
lean_dec_ref(v_a_3214_);
v_tag_3236_ = 1;
struct lean_results_1 _res = {v___y_3228_, v_tag_3236_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__2___boxed(lean_object* v___x_3237_, lean_object* v_a_3238_, lean_object* v_a_3239_, lean_object* v_perms_3240_, lean_object* v_fnNames_3241_, lean_object* v_termMeasure_x3fs_3242_, lean_object* v_xs_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_){
_start:
{
size_t v___x_11659__boxed_3249_; lean_object* v_res_3250_; 
v___x_11659__boxed_3249_ = lean_unbox_usize(v___x_3237_);
lean_dec(v___x_3237_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__2(v___x_11659__boxed_3249_, v_a_3238_, v_a_3239_, v_perms_3240_, v_fnNames_3241_, v_termMeasure_x3fs_3242_, v_xs_3243_, v___y_3244_, v___y_3245_, v___y_3246_, v___y_3247_);
v_res_3250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3250_, 0, _res.v0);
}
lean_dec(v___y_3247_);
lean_dec_ref(v___y_3246_);
lean_dec(v___y_3245_);
lean_dec_ref(v___y_3244_);
lean_dec_ref(v_perms_3240_);
return v_res_3250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__0(size_t v_sz_3251_, size_t v_i_3252_, lean_object* v_bs_3253_){
_start:
{
uint8_t v___x_3254_; 
v___x_3254_ = lean_usize_dec_lt(v_i_3252_, v_sz_3251_);
if (v___x_3254_ == 0)
{
return v_bs_3253_;
}
else
{
lean_object* v_v_3255_; lean_object* v_declName_3256_; lean_object* v_numSectionVars_3257_; lean_object* v___x_3258_; lean_object* v_bs_x27_3259_; lean_object* v___x_3260_; size_t v___x_3261_; size_t v___x_3262_; lean_object* v___x_3263_; 
v_v_3255_ = lean_array_uget_borrowed(v_bs_3253_, v_i_3252_);
v_declName_3256_ = lean_ctor_get(v_v_3255_, 3);
lean_inc(v_declName_3256_);
v_numSectionVars_3257_ = lean_ctor_get(v_v_3255_, 5);
lean_inc(v_numSectionVars_3257_);
v___x_3258_ = lean_unsigned_to_nat(0u);
v_bs_x27_3259_ = lean_array_uset(v_bs_3253_, v_i_3252_, v___x_3258_);
v___x_3260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3260_, 0, v_declName_3256_);
lean_ctor_set(v___x_3260_, 1, v_numSectionVars_3257_);
v___x_3261_ = ((size_t)1ULL);
v___x_3262_ = lean_usize_add(v_i_3252_, v___x_3261_);
v___x_3263_ = lean_array_uset(v_bs_x27_3259_, v_i_3252_, v___x_3260_);
v_i_3252_ = v___x_3262_;
v_bs_3253_ = v___x_3263_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__0___boxed(lean_object* v_sz_3265_, lean_object* v_i_3266_, lean_object* v_bs_3267_){
_start:
{
size_t v_sz_boxed_3268_; size_t v_i_boxed_3269_; lean_object* v_res_3270_; 
v_sz_boxed_3268_ = lean_unbox_usize(v_sz_3265_);
lean_dec(v_sz_3265_);
v_i_boxed_3269_ = lean_unbox_usize(v_i_3266_);
lean_dec(v_i_3266_);
v_res_3270_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__0(v_sz_boxed_3268_, v_i_boxed_3269_, v_bs_3267_);
return v_res_3270_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___redArg(lean_object* v_fns_3271_, size_t v_sz_3272_, size_t v_i_3273_, lean_object* v_bs_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_){
_start:
{
uint8_t v___x_3278_; 
v___x_3278_ = lean_usize_dec_lt(v_i_3273_, v_sz_3272_);
if (v___x_3278_ == 0)
{
uint8_t v_tag_3279_; 
lean_dec_ref(v_fns_3271_);
v_tag_3279_ = 0;
struct lean_results_1 _res = {v_bs_3274_, v_tag_3279_};
return _res;
}
else
{
lean_object* v_v_3280_; lean_object* v_ref_3281_; uint8_t v_kind_3282_; lean_object* v_levelParams_3283_; lean_object* v_modifiers_3284_; lean_object* v_declName_3285_; lean_object* v_binders_3286_; lean_object* v_numSectionVars_3287_; lean_object* v_type_3288_; lean_object* v_value_3289_; lean_object* v_termination_3290_; lean_object* v___x_3292_; uint8_t v_isShared_3293_; uint8_t v_isSharedCheck_3307_; 
v_v_3280_ = lean_array_uget(v_bs_3274_, v_i_3273_);
v_ref_3281_ = lean_ctor_get(v_v_3280_, 0);
v_kind_3282_ = lean_ctor_get_uint8(v_v_3280_, sizeof(void*)*9);
v_levelParams_3283_ = lean_ctor_get(v_v_3280_, 1);
v_modifiers_3284_ = lean_ctor_get(v_v_3280_, 2);
v_declName_3285_ = lean_ctor_get(v_v_3280_, 3);
v_binders_3286_ = lean_ctor_get(v_v_3280_, 4);
v_numSectionVars_3287_ = lean_ctor_get(v_v_3280_, 5);
v_type_3288_ = lean_ctor_get(v_v_3280_, 6);
v_value_3289_ = lean_ctor_get(v_v_3280_, 7);
v_termination_3290_ = lean_ctor_get(v_v_3280_, 8);
v_isSharedCheck_3307_ = !lean_is_exclusive(v_v_3280_);
if (v_isSharedCheck_3307_ == 0)
{
v___x_3292_ = v_v_3280_;
v_isShared_3293_ = v_isSharedCheck_3307_;
goto v_resetjp_3291_;
}
else
{
lean_inc(v_termination_3290_);
lean_inc(v_value_3289_);
lean_inc(v_type_3288_);
lean_inc(v_numSectionVars_3287_);
lean_inc(v_binders_3286_);
lean_inc(v_declName_3285_);
lean_inc(v_modifiers_3284_);
lean_inc(v_levelParams_3283_);
lean_inc(v_ref_3281_);
lean_dec(v_v_3280_);
v___x_3292_ = lean_box(0);
v_isShared_3293_ = v_isSharedCheck_3307_;
goto v_resetjp_3291_;
}
v_resetjp_3291_:
{
lean_object* v___x_3294_; lean_object* v_bs_x27_3295_; lean_object* v___y_3296_; uint8_t v___y_3297_; 
v___x_3294_ = lean_unsigned_to_nat(0u);
v_bs_x27_3295_ = lean_array_uset(v_bs_3274_, v_i_3273_, v___x_3294_);
lean_inc_ref(v_fns_3271_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_preprocess(v_value_3289_, v_fns_3271_, v___y_3275_, v___y_3276_);
v___y_3296_ = _res.v0;
v___y_3297_ = _res.v1;
}
if (v___y_3297_ == 0)
{
lean_object* v___x_3299_; 
if (v_isShared_3293_ == 0)
{
lean_ctor_set(v___x_3292_, 7, v___y_3296_);
v___x_3299_ = v___x_3292_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v_ref_3281_);
lean_ctor_set(v_reuseFailAlloc_3305_, 1, v_levelParams_3283_);
lean_ctor_set(v_reuseFailAlloc_3305_, 2, v_modifiers_3284_);
lean_ctor_set(v_reuseFailAlloc_3305_, 3, v_declName_3285_);
lean_ctor_set(v_reuseFailAlloc_3305_, 4, v_binders_3286_);
lean_ctor_set(v_reuseFailAlloc_3305_, 5, v_numSectionVars_3287_);
lean_ctor_set(v_reuseFailAlloc_3305_, 6, v_type_3288_);
lean_ctor_set(v_reuseFailAlloc_3305_, 7, v___y_3296_);
lean_ctor_set(v_reuseFailAlloc_3305_, 8, v_termination_3290_);
lean_ctor_set_uint8(v_reuseFailAlloc_3305_, sizeof(void*)*9, v_kind_3282_);
v___x_3299_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
size_t v___x_3300_; size_t v___x_3301_; lean_object* v___x_3302_; 
v___x_3300_ = ((size_t)1ULL);
v___x_3301_ = lean_usize_add(v_i_3273_, v___x_3300_);
v___x_3302_ = lean_array_uset(v_bs_x27_3295_, v_i_3273_, v___x_3299_);
v_i_3273_ = v___x_3301_;
v_bs_3274_ = v___x_3302_;
goto _start;
}
}
else
{
uint8_t v_tag_3306_; 
lean_dec_ref(v_bs_x27_3295_);
lean_del_object(v___x_3292_);
lean_dec_ref(v_termination_3290_);
lean_dec_ref(v_type_3288_);
lean_dec(v_numSectionVars_3287_);
lean_dec(v_binders_3286_);
lean_dec(v_declName_3285_);
lean_dec_ref(v_modifiers_3284_);
lean_dec(v_levelParams_3283_);
lean_dec(v_ref_3281_);
lean_dec_ref(v_fns_3271_);
v_tag_3306_ = 1;
struct lean_results_1 _res = {v___y_3296_, v_tag_3306_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___redArg___boxed(lean_object* v_fns_3308_, lean_object* v_sz_3309_, lean_object* v_i_3310_, lean_object* v_bs_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_){
_start:
{
size_t v_sz_boxed_3315_; size_t v_i_boxed_3316_; lean_object* v_res_3317_; 
v_sz_boxed_3315_ = lean_unbox_usize(v_sz_3309_);
lean_dec(v_sz_3309_);
v_i_boxed_3316_ = lean_unbox_usize(v_i_3310_);
lean_dec(v_i_3310_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___redArg(v_fns_3308_, v_sz_boxed_3315_, v_i_boxed_3316_, v_bs_3311_, v___y_3312_, v___y_3313_);
v_res_3317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3317_, 0, _res.v0);
}
lean_dec(v___y_3313_);
lean_dec_ref(v___y_3312_);
return v_res_3317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1(lean_object* v_fns_3318_, size_t v_sz_3319_, size_t v_i_3320_, lean_object* v_bs_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___redArg(v_fns_3318_, v_sz_3319_, v_i_3320_, v_bs_3321_, v___y_3324_, v___y_3325_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___boxed(lean_object* v_fns_3329_, lean_object* v_sz_3330_, lean_object* v_i_3331_, lean_object* v_bs_3332_, lean_object* v___y_3333_, lean_object* v___y_3334_, lean_object* v___y_3335_, lean_object* v___y_3336_, lean_object* v___y_3337_){
_start:
{
size_t v_sz_boxed_3338_; size_t v_i_boxed_3339_; lean_object* v_res_3340_; 
v_sz_boxed_3338_ = lean_unbox_usize(v_sz_3330_);
lean_dec(v_sz_3330_);
v_i_boxed_3339_ = lean_unbox_usize(v_i_3331_);
lean_dec(v_i_3331_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1(v_fns_3329_, v_sz_boxed_3338_, v_i_boxed_3339_, v_bs_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_);
v_res_3340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3340_, 0, _res.v0);
}
lean_dec(v___y_3336_);
lean_dec_ref(v___y_3335_);
lean_dec(v___y_3334_);
lean_dec_ref(v___y_3333_);
return v_res_3340_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos(lean_object* v_preDefs_3341_, lean_object* v_termMeasure_x3fs_3342_, lean_object* v_a_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_){
_start:
{
lean_object* v___x_3348_; lean_object* v___x_3349_; size_t v_sz_3350_; size_t v___x_3351_; lean_object* v_fnNames_3352_; lean_object* v_fns_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___y_3357_; uint8_t v___y_3358_; 
v___x_3348_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__8___redArg___closed__0);
v___x_3349_ = l_Lean_Elab_instInhabitedPreDefinition_default;
v_sz_3350_ = lean_array_size(v_preDefs_3341_);
v___x_3351_ = ((size_t)0ULL);
lean_inc_ref_n(v_preDefs_3341_, 3);
v_fnNames_3352_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16(v_sz_3350_, v___x_3351_, v_preDefs_3341_);
v_fns_3353_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__0(v_sz_3350_, v___x_3351_, v_preDefs_3341_);
v___x_3354_ = lean_box_usize(v_sz_3350_);
v___x_3355_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed__const__1));
v___x_3356_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__1___boxed), 9, 4);
lean_closure_set(v___x_3356_, 0, v_fns_3353_);
lean_closure_set(v___x_3356_, 1, v___x_3354_);
lean_closure_set(v___x_3356_, 2, v___x_3355_);
lean_closure_set(v___x_3356_, 3, v_preDefs_3341_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(v_preDefs_3341_, v___x_3356_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_);
v___y_3357_ = _res.v0;
v___y_3358_ = _res.v1;
}
if (v___y_3358_ == 0)
{
lean_object* v___x_3359_; lean_object* v___y_3360_; uint8_t v___y_3361_; 
lean_inc_n(v___y_3357_, 2);
v___x_3359_ = lean_alloc_closure((void*)(l_Lean_Elab_getFixedParamPerms___boxed), 6, 1);
lean_closure_set(v___x_3359_, 0, v___y_3357_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg(v___y_3357_, v___x_3359_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_);
v___y_3360_ = _res.v0;
v___y_3361_ = _res.v1;
}
if (v___y_3361_ == 0)
{
lean_object* v_perms_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v_type_3365_; lean_object* v___x_3366_; lean_object* v___f_3367_; lean_object* v___x_3368_; 
v_perms_3362_ = lean_ctor_get(v___y_3360_, 1);
lean_inc_ref_n(v_perms_3362_, 2);
v___x_3363_ = lean_unsigned_to_nat(0u);
v___x_3364_ = lean_array_get_borrowed(v___x_3349_, v___y_3357_, v___x_3363_);
v_type_3365_ = lean_ctor_get(v___x_3364_, 6);
lean_inc_ref(v_type_3365_);
v___x_3366_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_withRecFunsAsAxioms___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__12___redArg___boxed__const__1));
v___f_3367_ = lean_alloc_closure((void*)(l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___lam__2___boxed), 12, 6);
lean_closure_set(v___f_3367_, 0, v___x_3366_);
lean_closure_set(v___f_3367_, 1, v___y_3360_);
lean_closure_set(v___f_3367_, 2, v___y_3357_);
lean_closure_set(v___f_3367_, 3, v_perms_3362_);
lean_closure_set(v___f_3367_, 4, v_fnNames_3352_);
lean_closure_set(v___f_3367_, 5, v_termMeasure_x3fs_3342_);
v___x_3368_ = lean_array_get(v___x_3348_, v_perms_3362_, v___x_3363_);
lean_dec_ref(v_perms_3362_);
return l_Lean_Elab_FixedParamPerm_forallTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__13___redArg(v___x_3368_, v_type_3365_, v___f_3367_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_);
}
else
{
uint8_t v_tag_3371_; 
lean_dec(v___y_3357_);
lean_dec_ref(v_fnNames_3352_);
lean_dec_ref(v_termMeasure_x3fs_3342_);
v_tag_3371_ = 1;
struct lean_results_1 _res = {v___y_3360_, v_tag_3371_};
return _res;
}
}
else
{
uint8_t v_tag_3372_; 
lean_dec_ref(v_fnNames_3352_);
lean_dec_ref(v_termMeasure_x3fs_3342_);
v_tag_3372_ = 1;
struct lean_results_1 _res = {v___y_3357_, v_tag_3372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos___boxed(lean_object* v_preDefs_3373_, lean_object* v_termMeasure_x3fs_3374_, lean_object* v_a_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_, lean_object* v_a_3379_){
_start:
{
lean_object* v_res_3380_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos(v_preDefs_3373_, v_termMeasure_x3fs_3374_, v_a_3375_, v_a_3376_, v_a_3377_, v_a_3378_);
v_res_3380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3380_, 0, _res.v0);
}
lean_dec(v_a_3378_);
lean_dec_ref(v_a_3377_);
lean_dec(v_a_3376_);
lean_dec_ref(v_a_3375_);
return v_res_3380_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4(lean_object* v_fst_3381_, lean_object* v_as_3382_, size_t v_sz_3383_, size_t v_i_3384_, lean_object* v_bs_3385_){
_start:
{
lean_object* v___x_3386_; 
v___x_3386_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___redArg(v_fst_3381_, v_sz_3383_, v_i_3384_, v_bs_3385_);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4___boxed(lean_object* v_fst_3387_, lean_object* v_as_3388_, lean_object* v_sz_3389_, lean_object* v_i_3390_, lean_object* v_bs_3391_){
_start:
{
size_t v_sz_boxed_3392_; size_t v_i_boxed_3393_; lean_object* v_res_3394_; 
v_sz_boxed_3392_ = lean_unbox_usize(v_sz_3389_);
lean_dec(v_sz_3389_);
v_i_boxed_3393_ = lean_unbox_usize(v_i_3390_);
lean_dec(v_i_3390_);
v_res_3394_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__4(v_fst_3387_, v_as_3388_, v_sz_boxed_3392_, v_i_boxed_3393_, v_bs_3391_);
lean_dec_ref(v_as_3388_);
lean_dec_ref(v_fst_3387_);
return v_res_3394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10(lean_object* v_00_u03b1_3395_, lean_object* v_lctx_3396_, lean_object* v_localInsts_3397_, lean_object* v_x_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___redArg(v_lctx_3396_, v_localInsts_3397_, v_x_3398_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10___boxed(lean_object* v_00_u03b1_3406_, lean_object* v_lctx_3407_, lean_object* v_localInsts_3408_, lean_object* v_x_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_){
_start:
{
lean_object* v_res_3415_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9_spec__10(v_00_u03b1_3406_, v_lctx_3407_, v_localInsts_3408_, v_x_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_);
v_res_3415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3415_, 0, _res.v0);
}
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
lean_dec(v___y_3411_);
lean_dec_ref(v___y_3410_);
return v_res_3415_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9(lean_object* v_00_u03b1_3416_, lean_object* v_fvarIds_3417_, lean_object* v_k_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_){
_start:
{
return l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___redArg(v_fvarIds_3417_, v_k_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9___boxed(lean_object* v_00_u03b1_3426_, lean_object* v_fvarIds_3427_, lean_object* v_k_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_){
_start:
{
lean_object* v_res_3434_; 
{
struct lean_results_1 _res = l_Lean_Meta_withErasedFVars___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__9(v_00_u03b1_3426_, v_fvarIds_3427_, v_k_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_);
v_res_3434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3434_, 0, _res.v0);
}
lean_dec(v___y_3432_);
lean_dec_ref(v___y_3431_);
lean_dec(v___y_3430_);
lean_dec_ref(v___y_3429_);
lean_dec_ref(v_fvarIds_3427_);
return v_res_3434_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Array_repr___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__10_spec__15(lean_object* v_a_3435_){
_start:
{
lean_object* v___x_3436_; 
v___x_3436_ = lean_nat_to_int(v_a_3435_);
return v___x_3436_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12(lean_object* v___x_3437_, lean_object* v_xs_3438_, lean_object* v_as_3439_, size_t v_sz_3440_, size_t v_i_3441_, lean_object* v_bs_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___redArg(v___x_3437_, v_xs_3438_, v_sz_3440_, v_i_3441_, v_bs_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12___boxed(lean_object* v___x_3450_, lean_object* v_xs_3451_, lean_object* v_as_3452_, lean_object* v_sz_3453_, lean_object* v_i_3454_, lean_object* v_bs_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_){
_start:
{
size_t v_sz_boxed_3461_; size_t v_i_boxed_3462_; lean_object* v_res_3463_; 
v_sz_boxed_3461_ = lean_unbox_usize(v_sz_3453_);
lean_dec(v_sz_3453_);
v_i_boxed_3462_ = lean_unbox_usize(v_i_3454_);
lean_dec(v_i_3454_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos_spec__12(v___x_3450_, v_xs_3451_, v_as_3452_, v_sz_boxed_3461_, v_i_boxed_3462_, v_bs_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_);
v_res_3463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3463_, 0, _res.v0);
}
lean_dec(v___y_3459_);
lean_dec_ref(v___y_3458_);
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3456_);
lean_dec_ref(v_as_3452_);
lean_dec_ref(v___x_3450_);
return v_res_3463_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_reportTermMeasure___lam__0(lean_object* v_xs_3464_, lean_object* v_x_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_){
_start:
{
lean_object* v___x_3471_; uint8_t v_tag_3472_; 
v___x_3471_ = lean_array_get_size(v_xs_3464_);
v_tag_3472_ = 0;
struct lean_results_1 _res = {v___x_3471_, v_tag_3472_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_reportTermMeasure___lam__0___boxed(lean_object* v_xs_3473_, lean_object* v_x_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
lean_object* v_res_3480_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_reportTermMeasure___lam__0(v_xs_3473_, v_x_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_);
v_res_3480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3480_, 0, _res.v0);
}
lean_dec(v___y_3478_);
lean_dec_ref(v___y_3477_);
lean_dec(v___y_3476_);
lean_dec_ref(v___y_3475_);
lean_dec_ref(v_x_3474_);
lean_dec_ref(v_xs_3473_);
return v_res_3480_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_reportTermMeasure___lam__1(lean_object* v___x_3481_, lean_object* v_recArgPos_3482_, lean_object* v_xs_3483_, lean_object* v_x_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_){
_start:
{
lean_object* v___x_3490_; uint8_t v___x_3491_; uint8_t v___x_3492_; uint8_t v___x_3493_; 
v___x_3490_ = lean_array_get_borrowed(v___x_3481_, v_xs_3483_, v_recArgPos_3482_);
v___x_3491_ = 0;
v___x_3492_ = 1;
v___x_3493_ = 1;
lean_inc(v___x_3490_);
return l_Lean_Meta_mkLambdaFVars(v_xs_3483_, v___x_3490_, v___x_3491_, v___x_3492_, v___x_3491_, v___x_3492_, v___x_3493_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_reportTermMeasure___lam__1___boxed(lean_object* v___x_3496_, lean_object* v_recArgPos_3497_, lean_object* v_xs_3498_, lean_object* v_x_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_){
_start:
{
lean_object* v_res_3505_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_reportTermMeasure___lam__1(v___x_3496_, v_recArgPos_3497_, v_xs_3498_, v_x_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
v_res_3505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3505_, 0, _res.v0);
}
lean_dec(v___y_3503_);
lean_dec_ref(v___y_3502_);
lean_dec(v___y_3501_);
lean_dec_ref(v___y_3500_);
lean_dec_ref(v_x_3499_);
lean_dec_ref(v_xs_3498_);
lean_dec(v_recArgPos_3497_);
lean_dec_ref(v___x_3496_);
return v_res_3505_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_reportTermMeasure(lean_object* v_preDef_3517_, lean_object* v_recArgPos_3518_, lean_object* v_a_3519_, lean_object* v_a_3520_, lean_object* v_a_3521_, lean_object* v_a_3522_){
_start:
{
lean_object* v_termination_3524_; lean_object* v_terminationBy_x3f_x3f_3525_; 
v_termination_3524_ = lean_ctor_get(v_preDef_3517_, 8);
lean_inc_ref(v_termination_3524_);
v_terminationBy_x3f_x3f_3525_ = lean_ctor_get(v_termination_3524_, 1);
lean_inc(v_terminationBy_x3f_x3f_3525_);
if (lean_obj_tag(v_terminationBy_x3f_x3f_3525_) == 1)
{
lean_object* v_value_3526_; lean_object* v_extraParams_3527_; lean_object* v_val_3528_; lean_object* v___f_3529_; lean_object* v___x_3530_; lean_object* v___f_3531_; uint8_t v___x_3532_; lean_object* v___y_3533_; uint8_t v___y_3534_; 
v_value_3526_ = lean_ctor_get(v_preDef_3517_, 7);
lean_inc_ref_n(v_value_3526_, 2);
lean_dec_ref(v_preDef_3517_);
v_extraParams_3527_ = lean_ctor_get(v_termination_3524_, 5);
lean_inc(v_extraParams_3527_);
lean_dec_ref(v_termination_3524_);
v_val_3528_ = lean_ctor_get(v_terminationBy_x3f_x3f_3525_, 0);
lean_inc(v_val_3528_);
lean_dec_ref_known(v_terminationBy_x3f_x3f_3525_, 1);
v___f_3529_ = ((lean_object*)(l_Lean_Elab_Structural_reportTermMeasure___closed__0));
v___x_3530_ = l_Lean_instInhabitedExpr;
v___f_3531_ = lean_alloc_closure((void*)(l_Lean_Elab_Structural_reportTermMeasure___lam__1___boxed), 9, 2);
lean_closure_set(v___f_3531_, 0, v___x_3530_);
lean_closure_set(v___f_3531_, 1, v_recArgPos_3518_);
v___x_3532_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg(v_value_3526_, v___f_3531_, v___x_3532_, v_a_3519_, v_a_3520_, v_a_3521_, v_a_3522_);
v___y_3533_ = _res.v0;
v___y_3534_ = _res.v1;
}
if (v___y_3534_ == 0)
{
lean_object* v___x_3535_; uint8_t v___x_3536_; lean_object* v___x_3537_; lean_object* v___y_3538_; uint8_t v___y_3539_; 
v___x_3535_ = lean_box(0);
v___x_3536_ = 1;
v___x_3537_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3537_, 0, v___x_3535_);
lean_ctor_set(v___x_3537_, 1, v___y_3533_);
lean_ctor_set_uint8(v___x_3537_, sizeof(void*)*2, v___x_3536_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaTelescope___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__1___redArg(v_value_3526_, v___f_3529_, v___x_3532_, v_a_3519_, v_a_3520_, v_a_3521_, v_a_3522_);
v___y_3538_ = _res.v0;
v___y_3539_ = _res.v1;
}
if (v___y_3539_ == 0)
{
lean_object* v___y_3540_; uint8_t v___y_3541_; 
{
struct lean_results_1 _res = l_Lean_Elab_TerminationMeasure_delab(v___y_3538_, v_extraParams_3527_, v___x_3537_, v_a_3519_, v_a_3520_, v_a_3521_, v_a_3522_);
v___y_3540_ = _res.v0;
v___y_3541_ = _res.v1;
}
lean_dec(v___y_3538_);
if (v___y_3541_ == 0)
{
lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; uint8_t v___x_3547_; lean_object* v___x_3548_; 
v___x_3542_ = ((lean_object*)(l_Lean_Elab_Structural_reportTermMeasure___closed__5));
v___x_3543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3543_, 0, v___x_3542_);
lean_ctor_set(v___x_3543_, 1, v___y_3540_);
v___x_3544_ = lean_box(0);
v___x_3545_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3545_, 0, v___x_3543_);
lean_ctor_set(v___x_3545_, 1, v___x_3544_);
lean_ctor_set(v___x_3545_, 2, v___x_3544_);
lean_ctor_set(v___x_3545_, 3, v___x_3544_);
lean_ctor_set(v___x_3545_, 4, v___x_3544_);
lean_ctor_set(v___x_3545_, 5, v___x_3544_);
v___x_3546_ = ((lean_object*)(l_Lean_Elab_Structural_reportTermMeasure___closed__6));
v___x_3547_ = 4;
v___x_3548_ = l_Lean_MessageData_nil;
return l_Lean_Meta_Tactic_TryThis_addSuggestion(v_val_3528_, v___x_3545_, v___x_3544_, v___x_3546_, v___x_3544_, v___x_3547_, v___x_3548_, v_a_3521_, v_a_3522_);
}
else
{
uint8_t v_tag_3551_; 
lean_dec(v_val_3528_);
v_tag_3551_ = 1;
struct lean_results_1 _res = {v___y_3540_, v_tag_3551_};
return _res;
}
}
else
{
uint8_t v_tag_3552_; 
lean_dec_ref_known(v___x_3537_, 2);
lean_dec(v_val_3528_);
lean_dec(v_extraParams_3527_);
v_tag_3552_ = 1;
struct lean_results_1 _res = {v___y_3538_, v_tag_3552_};
return _res;
}
}
else
{
uint8_t v_tag_3553_; 
lean_dec(v_val_3528_);
lean_dec(v_extraParams_3527_);
lean_dec_ref(v_value_3526_);
v_tag_3553_ = 1;
struct lean_results_1 _res = {v___y_3533_, v_tag_3553_};
return _res;
}
}
else
{
lean_object* v___x_3554_; uint8_t v_tag_3555_; 
lean_dec(v_terminationBy_x3f_x3f_3525_);
lean_dec_ref(v_termination_3524_);
lean_dec(v_recArgPos_3518_);
lean_dec_ref(v_preDef_3517_);
v___x_3554_ = lean_box(0);
v_tag_3555_ = 0;
struct lean_results_1 _res = {v___x_3554_, v_tag_3555_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_reportTermMeasure___boxed(lean_object* v_preDef_3556_, lean_object* v_recArgPos_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_){
_start:
{
lean_object* v_res_3563_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_reportTermMeasure(v_preDef_3556_, v_recArgPos_3557_, v_a_3558_, v_a_3559_, v_a_3560_, v_a_3561_);
v_res_3563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3563_, 0, _res.v0);
}
lean_dec(v_a_3561_);
lean_dec_ref(v_a_3560_);
lean_dec(v_a_3559_);
lean_dec_ref(v_a_3558_);
return v_res_3563_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___redArg(lean_object* v_as_3564_, size_t v_sz_3565_, size_t v_i_3566_, lean_object* v_b_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_){
_start:
{
uint8_t v___x_3573_; 
v___x_3573_ = lean_usize_dec_lt(v_i_3566_, v_sz_3565_);
if (v___x_3573_ == 0)
{
uint8_t v_tag_3574_; 
v_tag_3574_ = 0;
struct lean_results_1 _res = {v_b_3567_, v_tag_3574_};
return _res;
}
else
{
lean_object* v_a_3575_; lean_object* v_declName_3576_; lean_object* v___x_3577_; lean_object* v___y_3578_; uint8_t v___y_3579_; 
v_a_3575_ = lean_array_uget_borrowed(v_as_3564_, v_i_3566_);
v_declName_3576_ = lean_ctor_get(v_a_3575_, 3);
v___x_3577_ = lean_box(0);
lean_inc(v_declName_3576_);
{
struct lean_results_1 _res = l_Lean_Meta_saveEqnAffectingOptions(v_declName_3576_, v___y_3568_, v___y_3569_, v___y_3570_, v___y_3571_);
v___y_3578_ = _res.v0;
v___y_3579_ = _res.v1;
}
if (v___y_3579_ == 0)
{
size_t v___x_3580_; size_t v___x_3581_; 
lean_dec(v___y_3578_);
v___x_3580_ = ((size_t)1ULL);
v___x_3581_ = lean_usize_add(v_i_3566_, v___x_3580_);
v_i_3566_ = v___x_3581_;
v_b_3567_ = v___x_3577_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3578_, v___y_3579_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___redArg___boxed(lean_object* v_as_3584_, lean_object* v_sz_3585_, lean_object* v_i_3586_, lean_object* v_b_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_){
_start:
{
size_t v_sz_boxed_3593_; size_t v_i_boxed_3594_; lean_object* v_res_3595_; 
v_sz_boxed_3593_ = lean_unbox_usize(v_sz_3585_);
lean_dec(v_sz_3585_);
v_i_boxed_3594_ = lean_unbox_usize(v_i_3586_);
lean_dec(v_i_3586_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___redArg(v_as_3584_, v_sz_boxed_3593_, v_i_boxed_3594_, v_b_3587_, v___y_3588_, v___y_3589_, v___y_3590_, v___y_3591_);
v_res_3595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3595_, 0, _res.v0);
}
lean_dec(v___y_3591_);
lean_dec_ref(v___y_3590_);
lean_dec(v___y_3589_);
lean_dec_ref(v___y_3588_);
lean_dec_ref(v_as_3584_);
return v_res_3595_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__1(lean_object* v_a_3596_, lean_object* v_fst_3597_, lean_object* v_docCtx_3598_, lean_object* v_snd_3599_, lean_object* v_as_3600_, size_t v_sz_3601_, size_t v_i_3602_, lean_object* v_b_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_){
_start:
{
uint8_t v___x_3611_; 
v___x_3611_ = lean_usize_dec_lt(v_i_3602_, v_sz_3601_);
if (v___x_3611_ == 0)
{
uint8_t v_tag_3612_; 
lean_dec_ref(v_snd_3599_);
lean_dec_ref(v_docCtx_3598_);
lean_dec_ref(v_a_3596_);
v_tag_3612_ = 0;
struct lean_results_1 _res = {v_b_3603_, v_tag_3612_};
return _res;
}
else
{
lean_object* v_array_3613_; lean_object* v_start_3614_; lean_object* v_stop_3615_; uint8_t v___x_3616_; 
v_array_3613_ = lean_ctor_get(v_b_3603_, 0);
v_start_3614_ = lean_ctor_get(v_b_3603_, 1);
v_stop_3615_ = lean_ctor_get(v_b_3603_, 2);
v___x_3616_ = lean_nat_dec_lt(v_start_3614_, v_stop_3615_);
if (v___x_3616_ == 0)
{
uint8_t v_tag_3617_; 
lean_dec_ref(v_snd_3599_);
lean_dec_ref(v_docCtx_3598_);
lean_dec_ref(v_a_3596_);
v_tag_3617_ = 0;
struct lean_results_1 _res = {v_b_3603_, v_tag_3617_};
return _res;
}
else
{
lean_object* v___x_3619_; uint8_t v_isShared_3620_; uint8_t v_isSharedCheck_3663_; 
lean_inc(v_stop_3615_);
lean_inc(v_start_3614_);
lean_inc_ref(v_array_3613_);
v_isSharedCheck_3663_ = !lean_is_exclusive(v_b_3603_);
if (v_isSharedCheck_3663_ == 0)
{
lean_object* v_unused_3664_; lean_object* v_unused_3665_; lean_object* v_unused_3666_; 
v_unused_3664_ = lean_ctor_get(v_b_3603_, 2);
lean_dec(v_unused_3664_);
v_unused_3665_ = lean_ctor_get(v_b_3603_, 1);
lean_dec(v_unused_3665_);
v_unused_3666_ = lean_ctor_get(v_b_3603_, 0);
lean_dec(v_unused_3666_);
v___x_3619_ = v_b_3603_;
v_isShared_3620_ = v_isSharedCheck_3663_;
goto v_resetjp_3618_;
}
else
{
lean_dec(v_b_3603_);
v___x_3619_ = lean_box(0);
v_isShared_3620_ = v_isSharedCheck_3663_;
goto v_resetjp_3618_;
}
v_resetjp_3618_:
{
lean_object* v_a_3621_; uint8_t v_kind_3622_; lean_object* v_type_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3628_; 
v_a_3621_ = lean_array_uget_borrowed(v_as_3600_, v_i_3602_);
v_kind_3622_ = lean_ctor_get_uint8(v_a_3621_, sizeof(void*)*9);
v_type_3623_ = lean_ctor_get(v_a_3621_, 6);
v___x_3624_ = lean_array_fget(v_array_3613_, v_start_3614_);
v___x_3625_ = lean_unsigned_to_nat(1u);
v___x_3626_ = lean_nat_add(v_start_3614_, v___x_3625_);
lean_dec(v_start_3614_);
if (v_isShared_3620_ == 0)
{
lean_ctor_set(v___x_3619_, 1, v___x_3626_);
v___x_3628_ = v___x_3619_;
goto v_reusejp_3627_;
}
else
{
lean_object* v_reuseFailAlloc_3662_; 
v_reuseFailAlloc_3662_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3662_, 0, v_array_3613_);
lean_ctor_set(v_reuseFailAlloc_3662_, 1, v___x_3626_);
lean_ctor_set(v_reuseFailAlloc_3662_, 2, v_stop_3615_);
v___x_3628_ = v_reuseFailAlloc_3662_;
goto v_reusejp_3627_;
}
v_reusejp_3627_:
{
lean_object* v_preDef_3630_; lean_object* v___y_3631_; lean_object* v___y_3632_; lean_object* v___y_3633_; lean_object* v___y_3634_; lean_object* v___y_3635_; lean_object* v___y_3636_; uint8_t v___x_3648_; 
v___x_3648_ = l_Lean_Elab_DefKind_isTheorem(v_kind_3622_);
if (v___x_3648_ == 0)
{
lean_object* v___y_3649_; uint8_t v___y_3650_; 
lean_inc_ref(v_type_3623_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_3623_, v___y_3606_, v___y_3607_, v___y_3608_, v___y_3609_);
v___y_3649_ = _res.v0;
v___y_3650_ = _res.v1;
}
if (v___y_3650_ == 0)
{
uint8_t v___x_3651_; 
v___x_3651_ = lean_unbox(v___y_3649_);
lean_dec(v___y_3649_);
if (v___x_3651_ == 0)
{
lean_object* v___y_3652_; uint8_t v___y_3653_; 
lean_inc(v_a_3621_);
{
struct lean_results_1 _res = l_Lean_Elab_abstractNestedProofs(v_a_3621_, v___x_3616_, v___y_3606_, v___y_3607_, v___y_3608_, v___y_3609_);
v___y_3652_ = _res.v0;
v___y_3653_ = _res.v1;
}
if (v___y_3653_ == 0)
{
size_t v_sz_3654_; size_t v___x_3655_; lean_object* v___x_3656_; lean_object* v___y_3657_; uint8_t v___y_3658_; 
v_sz_3654_ = lean_array_size(v_a_3596_);
v___x_3655_ = ((size_t)0ULL);
lean_inc_ref(v_a_3596_);
v___x_3656_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16(v_sz_3654_, v___x_3655_, v_a_3596_);
lean_inc_ref(v_snd_3599_);
lean_inc(v___y_3652_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_registerEqnsInfo(v___y_3652_, v___x_3656_, v___x_3624_, v_snd_3599_, v___y_3608_, v___y_3609_);
v___y_3657_ = _res.v0;
v___y_3658_ = _res.v1;
}
if (v___y_3658_ == 0)
{
lean_dec(v___y_3657_);
v_preDef_3630_ = v___y_3652_;
v___y_3631_ = v___y_3604_;
v___y_3632_ = v___y_3605_;
v___y_3633_ = v___y_3606_;
v___y_3634_ = v___y_3607_;
v___y_3635_ = v___y_3608_;
v___y_3636_ = v___y_3609_;
goto v___jp_3629_;
}
else
{
uint8_t v_tag_3659_; 
lean_dec(v___y_3652_);
lean_dec_ref(v___x_3628_);
lean_dec_ref(v_snd_3599_);
lean_dec_ref(v_docCtx_3598_);
lean_dec_ref(v_a_3596_);
v_tag_3659_ = 1;
struct lean_results_1 _res = {v___y_3657_, v_tag_3659_};
return _res;
}
}
else
{
uint8_t v_tag_3660_; 
lean_dec_ref(v___x_3628_);
lean_dec(v___x_3624_);
lean_dec_ref(v_snd_3599_);
lean_dec_ref(v_docCtx_3598_);
lean_dec_ref(v_a_3596_);
v_tag_3660_ = 1;
struct lean_results_1 _res = {v___y_3652_, v_tag_3660_};
return _res;
}
}
else
{
lean_dec(v___x_3624_);
lean_inc(v_a_3621_);
v_preDef_3630_ = v_a_3621_;
v___y_3631_ = v___y_3604_;
v___y_3632_ = v___y_3605_;
v___y_3633_ = v___y_3606_;
v___y_3634_ = v___y_3607_;
v___y_3635_ = v___y_3608_;
v___y_3636_ = v___y_3609_;
goto v___jp_3629_;
}
}
else
{
uint8_t v_tag_3661_; 
lean_dec_ref(v___x_3628_);
lean_dec(v___x_3624_);
lean_dec_ref(v_snd_3599_);
lean_dec_ref(v_docCtx_3598_);
lean_dec_ref(v_a_3596_);
v_tag_3661_ = 1;
struct lean_results_1 _res = {v___y_3649_, v_tag_3661_};
return _res;
}
}
else
{
lean_dec(v___x_3624_);
lean_inc(v_a_3621_);
v_preDef_3630_ = v_a_3621_;
v___y_3631_ = v___y_3604_;
v___y_3632_ = v___y_3605_;
v___y_3633_ = v___y_3606_;
v___y_3634_ = v___y_3607_;
v___y_3635_ = v___y_3608_;
v___y_3636_ = v___y_3609_;
goto v___jp_3629_;
}
v___jp_3629_:
{
size_t v_sz_3637_; size_t v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___y_3641_; uint8_t v___y_3642_; 
v_sz_3637_ = lean_array_size(v_a_3596_);
v___x_3638_ = ((size_t)0ULL);
lean_inc_ref(v_a_3596_);
v___x_3639_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16(v_sz_3637_, v___x_3638_, v_a_3596_);
v___x_3640_ = l_Array_zip___redArg(v___x_3639_, v_fst_3597_);
lean_dec_ref(v___x_3639_);
lean_inc_ref(v_docCtx_3598_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_addSmartUnfoldingDef(v_docCtx_3598_, v_preDef_3630_, v___x_3640_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_, v___y_3635_, v___y_3636_);
v___y_3641_ = _res.v0;
v___y_3642_ = _res.v1;
}
if (v___y_3642_ == 0)
{
size_t v___x_3643_; size_t v___x_3644_; 
lean_dec(v___y_3641_);
v___x_3643_ = ((size_t)1ULL);
v___x_3644_ = lean_usize_add(v_i_3602_, v___x_3643_);
v_i_3602_ = v___x_3644_;
v_b_3603_ = v___x_3628_;
goto _start;
}
else
{
uint8_t v_tag_3647_; 
lean_dec_ref(v___x_3628_);
lean_dec_ref(v_snd_3599_);
lean_dec_ref(v_docCtx_3598_);
lean_dec_ref(v_a_3596_);
v_tag_3647_ = 1;
struct lean_results_1 _res = {v___y_3641_, v_tag_3647_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__1___boxed(lean_object* v_a_3667_, lean_object* v_fst_3668_, lean_object* v_docCtx_3669_, lean_object* v_snd_3670_, lean_object* v_as_3671_, lean_object* v_sz_3672_, lean_object* v_i_3673_, lean_object* v_b_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
size_t v_sz_boxed_3682_; size_t v_i_boxed_3683_; lean_object* v_res_3684_; 
v_sz_boxed_3682_ = lean_unbox_usize(v_sz_3672_);
lean_dec(v_sz_3672_);
v_i_boxed_3683_ = lean_unbox_usize(v_i_3673_);
lean_dec(v_i_3673_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__1(v_a_3667_, v_fst_3668_, v_docCtx_3669_, v_snd_3670_, v_as_3671_, v_sz_boxed_3682_, v_i_boxed_3683_, v_b_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_);
v_res_3684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3684_, 0, _res.v0);
}
lean_dec(v___y_3680_);
lean_dec_ref(v___y_3679_);
lean_dec(v___y_3678_);
lean_dec_ref(v___y_3677_);
lean_dec(v___y_3676_);
lean_dec_ref(v___y_3675_);
lean_dec_ref(v_as_3671_);
lean_dec_ref(v_fst_3668_);
return v_res_3684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__0(lean_object* v___x_3685_, lean_object* v_e_3686_){
_start:
{
lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3687_ = l_Lean_indentD(v_e_3686_);
v___x_3688_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3688_, 0, v___x_3685_);
lean_ctor_set(v___x_3688_, 1, v___x_3687_);
return v___x_3688_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__1(lean_object* v_docCtx_3689_, lean_object* v_a_3690_, uint8_t v___x_3691_, lean_object* v___x_3692_, uint8_t v___x_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_){
_start:
{
return l_Lean_Elab_addNonRec(v_docCtx_3689_, v_a_3690_, v___x_3691_, v___x_3692_, v___x_3693_, v___x_3691_, v___x_3693_, v___x_3693_, v___y_3694_, v___y_3695_, v___y_3696_, v___y_3697_, v___y_3698_, v___y_3699_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__1___boxed(lean_object* v_docCtx_3703_, lean_object* v_a_3704_, lean_object* v___x_3705_, lean_object* v___x_3706_, lean_object* v___x_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_){
_start:
{
uint8_t v___x_8258__boxed_3715_; uint8_t v___x_8260__boxed_3716_; lean_object* v_res_3717_; 
v___x_8258__boxed_3715_ = lean_unbox(v___x_3705_);
v___x_8260__boxed_3716_ = lean_unbox(v___x_3707_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__1(v_docCtx_3703_, v_a_3704_, v___x_8258__boxed_3715_, v___x_3706_, v___x_8260__boxed_3716_, v___y_3708_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_, v___y_3713_);
v_res_3717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3717_, 0, _res.v0);
}
lean_dec(v___y_3713_);
lean_dec_ref(v___y_3712_);
lean_dec(v___y_3711_);
lean_dec_ref(v___y_3710_);
lean_dec(v___y_3709_);
lean_dec_ref(v___y_3708_);
return v_res_3717_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__1(void){
_start:
{
lean_object* v___x_3719_; lean_object* v___x_3720_; 
v___x_3719_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__0));
v___x_3720_ = l_Lean_stringToMessageData(v___x_3719_);
return v___x_3720_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__2(void){
_start:
{
lean_object* v___x_3721_; lean_object* v___f_3722_; 
v___x_3721_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__1);
v___f_3722_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__0), 2, 1);
lean_closure_set(v___f_3722_, 0, v___x_3721_);
return v___f_3722_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5(lean_object* v_names_3723_, lean_object* v_docCtx_3724_, lean_object* v_as_3725_, size_t v_i_3726_, size_t v_stop_3727_, lean_object* v_b_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_){
_start:
{
uint8_t v___x_3736_; 
v___x_3736_ = lean_usize_dec_eq(v_i_3726_, v_stop_3727_);
if (v___x_3736_ == 0)
{
lean_object* v___x_3737_; lean_object* v___y_3738_; uint8_t v___y_3739_; 
v___x_3737_ = lean_array_uget_borrowed(v_as_3725_, v_i_3726_);
lean_inc(v___x_3737_);
{
struct lean_results_1 _res = l_Lean_Elab_eraseRecAppSyntax(v___x_3737_, v___y_3733_, v___y_3734_);
v___y_3738_ = _res.v0;
v___y_3739_ = _res.v1;
}
if (v___y_3739_ == 0)
{
lean_object* v___f_3740_; lean_object* v___x_3741_; uint8_t v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___f_3745_; lean_object* v___y_3746_; uint8_t v___y_3747_; 
v___f_3740_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___closed__2);
lean_inc_ref(v_names_3723_);
v___x_3741_ = lean_array_to_list(v_names_3723_);
v___x_3742_ = 1;
v___x_3743_ = lean_box(v___x_3736_);
v___x_3744_ = lean_box(v___x_3742_);
lean_inc(v___y_3730_);
lean_inc_ref(v___y_3729_);
lean_inc_ref(v_docCtx_3724_);
v___f_3745_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___lam__1___boxed), 12, 7);
lean_closure_set(v___f_3745_, 0, v_docCtx_3724_);
lean_closure_set(v___f_3745_, 1, v___y_3738_);
lean_closure_set(v___f_3745_, 2, v___x_3743_);
lean_closure_set(v___f_3745_, 3, v___x_3741_);
lean_closure_set(v___f_3745_, 4, v___x_3744_);
lean_closure_set(v___f_3745_, 5, v___y_3729_);
lean_closure_set(v___f_3745_, 6, v___y_3730_);
{
struct lean_results_1 _res = l_Lean_Meta_mapErrorImp___redArg(v___f_3745_, v___f_3740_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_);
v___y_3746_ = _res.v0;
v___y_3747_ = _res.v1;
}
if (v___y_3747_ == 0)
{
size_t v___x_3748_; size_t v___x_3749_; 
v___x_3748_ = ((size_t)1ULL);
v___x_3749_ = lean_usize_add(v_i_3726_, v___x_3748_);
v_i_3726_ = v___x_3749_;
v_b_3728_ = v___y_3746_;
goto _start;
}
else
{
uint8_t v_tag_3752_; 
lean_dec_ref(v_docCtx_3724_);
lean_dec_ref(v_names_3723_);
v_tag_3752_ = 1;
struct lean_results_1 _res = {v___y_3746_, v_tag_3752_};
return _res;
}
}
else
{
uint8_t v_tag_3753_; 
lean_dec_ref(v_docCtx_3724_);
lean_dec_ref(v_names_3723_);
v_tag_3753_ = 1;
struct lean_results_1 _res = {v___y_3738_, v_tag_3753_};
return _res;
}
}
else
{
uint8_t v_tag_3754_; 
lean_dec_ref(v_docCtx_3724_);
lean_dec_ref(v_names_3723_);
v_tag_3754_ = 0;
struct lean_results_1 _res = {v_b_3728_, v_tag_3754_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5___boxed(lean_object* v_names_3755_, lean_object* v_docCtx_3756_, lean_object* v_as_3757_, lean_object* v_i_3758_, lean_object* v_stop_3759_, lean_object* v_b_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_){
_start:
{
size_t v_i_boxed_3768_; size_t v_stop_boxed_3769_; lean_object* v_res_3770_; 
v_i_boxed_3768_ = lean_unbox_usize(v_i_3758_);
lean_dec(v_i_3758_);
v_stop_boxed_3769_ = lean_unbox_usize(v_stop_3759_);
lean_dec(v_stop_3759_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5(v_names_3755_, v_docCtx_3756_, v_as_3757_, v_i_boxed_3768_, v_stop_boxed_3769_, v_b_3760_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_);
v_res_3770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3770_, 0, _res.v0);
}
lean_dec(v___y_3766_);
lean_dec_ref(v___y_3765_);
lean_dec(v___y_3764_);
lean_dec_ref(v___y_3763_);
lean_dec(v___y_3762_);
lean_dec_ref(v___y_3761_);
lean_dec_ref(v_as_3757_);
return v_res_3770_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___redArg(lean_object* v_as_3771_, size_t v_sz_3772_, size_t v_i_3773_, lean_object* v_b_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_){
_start:
{
uint8_t v___x_3780_; 
v___x_3780_ = lean_usize_dec_lt(v_i_3773_, v_sz_3772_);
if (v___x_3780_ == 0)
{
uint8_t v_tag_3781_; 
v_tag_3781_ = 0;
struct lean_results_1 _res = {v_b_3774_, v_tag_3781_};
return _res;
}
else
{
lean_object* v_array_3782_; lean_object* v_start_3783_; lean_object* v_stop_3784_; uint8_t v___x_3785_; 
v_array_3782_ = lean_ctor_get(v_b_3774_, 0);
v_start_3783_ = lean_ctor_get(v_b_3774_, 1);
v_stop_3784_ = lean_ctor_get(v_b_3774_, 2);
v___x_3785_ = lean_nat_dec_lt(v_start_3783_, v_stop_3784_);
if (v___x_3785_ == 0)
{
uint8_t v_tag_3786_; 
v_tag_3786_ = 0;
struct lean_results_1 _res = {v_b_3774_, v_tag_3786_};
return _res;
}
else
{
lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3804_; 
lean_inc(v_stop_3784_);
lean_inc(v_start_3783_);
lean_inc_ref(v_array_3782_);
v_isSharedCheck_3804_ = !lean_is_exclusive(v_b_3774_);
if (v_isSharedCheck_3804_ == 0)
{
lean_object* v_unused_3805_; lean_object* v_unused_3806_; lean_object* v_unused_3807_; 
v_unused_3805_ = lean_ctor_get(v_b_3774_, 2);
lean_dec(v_unused_3805_);
v_unused_3806_ = lean_ctor_get(v_b_3774_, 1);
lean_dec(v_unused_3806_);
v_unused_3807_ = lean_ctor_get(v_b_3774_, 0);
lean_dec(v_unused_3807_);
v___x_3788_ = v_b_3774_;
v_isShared_3789_ = v_isSharedCheck_3804_;
goto v_resetjp_3787_;
}
else
{
lean_dec(v_b_3774_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3804_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
lean_object* v_a_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3795_; 
v_a_3790_ = lean_array_uget_borrowed(v_as_3771_, v_i_3773_);
v___x_3791_ = lean_array_fget(v_array_3782_, v_start_3783_);
v___x_3792_ = lean_unsigned_to_nat(1u);
v___x_3793_ = lean_nat_add(v_start_3783_, v___x_3792_);
lean_dec(v_start_3783_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set(v___x_3788_, 1, v___x_3793_);
v___x_3795_ = v___x_3788_;
goto v_reusejp_3794_;
}
else
{
lean_object* v_reuseFailAlloc_3803_; 
v_reuseFailAlloc_3803_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3803_, 0, v_array_3782_);
lean_ctor_set(v_reuseFailAlloc_3803_, 1, v___x_3793_);
lean_ctor_set(v_reuseFailAlloc_3803_, 2, v_stop_3784_);
v___x_3795_ = v_reuseFailAlloc_3803_;
goto v_reusejp_3794_;
}
v_reusejp_3794_:
{
lean_object* v___y_3796_; uint8_t v___y_3797_; 
lean_inc(v_a_3790_);
{
struct lean_results_1 _res = l_Lean_Elab_Structural_reportTermMeasure(v___x_3791_, v_a_3790_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_);
v___y_3796_ = _res.v0;
v___y_3797_ = _res.v1;
}
if (v___y_3797_ == 0)
{
size_t v___x_3798_; size_t v___x_3799_; 
lean_dec(v___y_3796_);
v___x_3798_ = ((size_t)1ULL);
v___x_3799_ = lean_usize_add(v_i_3773_, v___x_3798_);
v_i_3773_ = v___x_3799_;
v_b_3774_ = v___x_3795_;
goto _start;
}
else
{
uint8_t v_tag_3802_; 
lean_dec_ref(v___x_3795_);
v_tag_3802_ = 1;
struct lean_results_1 _res = {v___y_3796_, v_tag_3802_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___redArg___boxed(lean_object* v_as_3808_, lean_object* v_sz_3809_, lean_object* v_i_3810_, lean_object* v_b_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_){
_start:
{
size_t v_sz_boxed_3817_; size_t v_i_boxed_3818_; lean_object* v_res_3819_; 
v_sz_boxed_3817_ = lean_unbox_usize(v_sz_3809_);
lean_dec(v_sz_3809_);
v_i_boxed_3818_ = lean_unbox_usize(v_i_3810_);
lean_dec(v_i_3810_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___redArg(v_as_3808_, v_sz_boxed_3817_, v_i_boxed_3818_, v_b_3811_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_);
v_res_3819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3819_, 0, _res.v0);
}
lean_dec(v___y_3815_);
lean_dec_ref(v___y_3814_);
lean_dec(v___y_3813_);
lean_dec_ref(v___y_3812_);
lean_dec_ref(v_as_3808_);
return v_res_3819_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___redArg(size_t v_sz_3820_, size_t v_i_3821_, lean_object* v_bs_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_){
_start:
{
uint8_t v___x_3826_; 
v___x_3826_ = lean_usize_dec_lt(v_i_3821_, v_sz_3820_);
if (v___x_3826_ == 0)
{
uint8_t v_tag_3827_; 
v_tag_3827_ = 0;
struct lean_results_1 _res = {v_bs_3822_, v_tag_3827_};
return _res;
}
else
{
lean_object* v_v_3828_; lean_object* v___x_3829_; lean_object* v_bs_x27_3830_; lean_object* v___y_3831_; uint8_t v___y_3832_; 
v_v_3828_ = lean_array_uget(v_bs_3822_, v_i_3821_);
v___x_3829_ = lean_unsigned_to_nat(0u);
v_bs_x27_3830_ = lean_array_uset(v_bs_3822_, v_i_3821_, v___x_3829_);
{
struct lean_results_1 _res = l_Lean_Elab_eraseRecAppSyntax(v_v_3828_, v___y_3823_, v___y_3824_);
v___y_3831_ = _res.v0;
v___y_3832_ = _res.v1;
}
if (v___y_3832_ == 0)
{
size_t v___x_3833_; size_t v___x_3834_; lean_object* v___x_3835_; 
v___x_3833_ = ((size_t)1ULL);
v___x_3834_ = lean_usize_add(v_i_3821_, v___x_3833_);
v___x_3835_ = lean_array_uset(v_bs_x27_3830_, v_i_3821_, v___y_3831_);
v_i_3821_ = v___x_3834_;
v_bs_3822_ = v___x_3835_;
goto _start;
}
else
{
uint8_t v_tag_3838_; 
lean_dec_ref(v_bs_x27_3830_);
v_tag_3838_ = 1;
struct lean_results_1 _res = {v___y_3831_, v_tag_3838_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___redArg___boxed(lean_object* v_sz_3839_, lean_object* v_i_3840_, lean_object* v_bs_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_){
_start:
{
size_t v_sz_boxed_3845_; size_t v_i_boxed_3846_; lean_object* v_res_3847_; 
v_sz_boxed_3845_ = lean_unbox_usize(v_sz_3839_);
lean_dec(v_sz_3839_);
v_i_boxed_3846_ = lean_unbox_usize(v_i_3840_);
lean_dec(v_i_3840_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___redArg(v_sz_boxed_3845_, v_i_boxed_3846_, v_bs_3841_, v___y_3842_, v___y_3843_);
v_res_3847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3847_, 0, _res.v0);
}
lean_dec(v___y_3843_);
lean_dec_ref(v___y_3842_);
return v_res_3847_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___redArg(lean_object* v_as_3848_, size_t v_sz_3849_, size_t v_i_3850_, lean_object* v_b_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_){
_start:
{
uint8_t v___x_3855_; 
v___x_3855_ = lean_usize_dec_lt(v_i_3850_, v_sz_3849_);
if (v___x_3855_ == 0)
{
uint8_t v_tag_3856_; 
v_tag_3856_ = 0;
struct lean_results_1 _res = {v_b_3851_, v_tag_3856_};
return _res;
}
else
{
lean_object* v_a_3857_; lean_object* v_declName_3858_; lean_object* v___x_3859_; lean_object* v___y_3860_; uint8_t v___y_3861_; 
v_a_3857_ = lean_array_uget_borrowed(v_as_3848_, v_i_3850_);
v_declName_3858_ = lean_ctor_get(v_a_3857_, 3);
v___x_3859_ = lean_box(0);
lean_inc(v_declName_3858_);
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v_declName_3858_, v___y_3852_, v___y_3853_);
v___y_3860_ = _res.v0;
v___y_3861_ = _res.v1;
}
if (v___y_3861_ == 0)
{
size_t v___x_3862_; size_t v___x_3863_; 
lean_dec(v___y_3860_);
v___x_3862_ = ((size_t)1ULL);
v___x_3863_ = lean_usize_add(v_i_3850_, v___x_3862_);
v_i_3850_ = v___x_3863_;
v_b_3851_ = v___x_3859_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3860_, v___y_3861_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___redArg___boxed(lean_object* v_as_3866_, lean_object* v_sz_3867_, lean_object* v_i_3868_, lean_object* v_b_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_){
_start:
{
size_t v_sz_boxed_3873_; size_t v_i_boxed_3874_; lean_object* v_res_3875_; 
v_sz_boxed_3873_ = lean_unbox_usize(v_sz_3867_);
lean_dec(v_sz_3867_);
v_i_boxed_3874_ = lean_unbox_usize(v_i_3868_);
lean_dec(v_i_3868_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___redArg(v_as_3866_, v_sz_boxed_3873_, v_i_boxed_3874_, v_b_3869_, v___y_3870_, v___y_3871_);
v_res_3875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3875_, 0, _res.v0);
}
lean_dec(v___y_3871_);
lean_dec_ref(v___y_3870_);
lean_dec_ref(v_as_3866_);
return v_res_3875_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Structural_structuralRecursion(lean_object* v_docCtx_3876_, lean_object* v_preDefs_3877_, lean_object* v_termMeasure_x3fs_3878_, lean_object* v_a_3879_, lean_object* v_a_3880_, lean_object* v_a_3881_, lean_object* v_a_3882_, lean_object* v_a_3883_, lean_object* v_a_3884_){
_start:
{
size_t v_sz_3886_; size_t v___x_3887_; lean_object* v_names_3888_; lean_object* v___y_3889_; uint8_t v___y_3890_; 
v_sz_3886_ = lean_array_size(v_preDefs_3877_);
v___x_3887_ = ((size_t)0ULL);
lean_inc_ref_n(v_preDefs_3877_, 2);
v_names_3888_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_elimMutualRecursion_spec__16(v_sz_3886_, v___x_3887_, v_preDefs_3877_);
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_Structural_Main_0__Lean_Elab_Structural_inferRecArgPos(v_preDefs_3877_, v_termMeasure_x3fs_3878_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_);
v___y_3889_ = _res.v0;
v___y_3890_ = _res.v1;
}
if (v___y_3890_ == 0)
{
lean_object* v_snd_3891_; lean_object* v_fst_3892_; lean_object* v_fst_3893_; lean_object* v_snd_3894_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; size_t v_sz_3919_; lean_object* v___y_3920_; uint8_t v___y_3921_; 
v_snd_3891_ = lean_ctor_get(v___y_3889_, 1);
lean_inc(v_snd_3891_);
v_fst_3892_ = lean_ctor_get(v___y_3889_, 0);
lean_inc(v_fst_3892_);
lean_dec(v___y_3889_);
v_fst_3893_ = lean_ctor_get(v_snd_3891_, 0);
lean_inc(v_fst_3893_);
v_snd_3894_ = lean_ctor_get(v_snd_3891_, 1);
lean_inc(v_snd_3894_);
lean_dec(v_snd_3891_);
v___x_3916_ = lean_unsigned_to_nat(0u);
v___x_3917_ = lean_array_get_size(v_preDefs_3877_);
lean_inc_ref(v_preDefs_3877_);
v___x_3918_ = l_Array_toSubarray___redArg(v_preDefs_3877_, v___x_3916_, v___x_3917_);
v_sz_3919_ = lean_array_size(v_fst_3892_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___redArg(v_fst_3892_, v_sz_3919_, v___x_3887_, v___x_3918_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_);
v___y_3920_ = _res.v0;
v___y_3921_ = _res.v1;
}
if (v___y_3921_ == 0)
{
lean_object* v___x_3922_; uint8_t v___x_3923_; 
lean_dec(v___y_3920_);
v___x_3922_ = lean_array_get_size(v_fst_3893_);
v___x_3923_ = lean_nat_dec_lt(v___x_3916_, v___x_3922_);
if (v___x_3923_ == 0)
{
lean_dec_ref(v_names_3888_);
goto v___jp_3895_;
}
else
{
lean_object* v___x_3924_; size_t v___x_3925_; lean_object* v___y_3926_; uint8_t v___y_3927_; 
v___x_3924_ = lean_box(0);
v___x_3925_ = lean_usize_of_nat(v___x_3922_);
lean_inc_ref(v_docCtx_3876_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Structural_structuralRecursion_spec__5(v_names_3888_, v_docCtx_3876_, v_fst_3893_, v___x_3887_, v___x_3925_, v___x_3924_, v_a_3879_, v_a_3880_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_);
v___y_3926_ = _res.v0;
v___y_3927_ = _res.v1;
}
if (v___y_3927_ == 0)
{
lean_dec(v___y_3926_);
goto v___jp_3895_;
}
else
{
lean_dec(v_snd_3894_);
lean_dec(v_fst_3893_);
lean_dec(v_fst_3892_);
lean_dec_ref(v_preDefs_3877_);
lean_dec_ref(v_docCtx_3876_);
struct lean_results_1 _res = {v___y_3926_, v___y_3927_};
return _res;
}
}
}
else
{
uint8_t v_tag_3928_; 
lean_dec(v_snd_3894_);
lean_dec(v_fst_3893_);
lean_dec(v_fst_3892_);
lean_dec_ref(v_names_3888_);
lean_dec_ref(v_preDefs_3877_);
lean_dec_ref(v_docCtx_3876_);
v_tag_3928_ = 1;
struct lean_results_1 _res = {v___y_3920_, v_tag_3928_};
return _res;
}
v___jp_3895_:
{
lean_object* v___y_3896_; uint8_t v___y_3897_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___redArg(v_sz_3886_, v___x_3887_, v_preDefs_3877_, v_a_3883_, v_a_3884_);
v___y_3896_ = _res.v0;
v___y_3897_ = _res.v1;
}
if (v___y_3897_ == 0)
{
lean_object* v___y_3898_; uint8_t v___y_3899_; 
lean_inc(v___y_3896_);
lean_inc_ref(v_docCtx_3876_);
{
struct lean_results_1 _res = l_Lean_Elab_addAndCompilePartialRec(v_docCtx_3876_, v___y_3896_, v_a_3879_, v_a_3880_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_);
v___y_3898_ = _res.v0;
v___y_3899_ = _res.v1;
}
if (v___y_3899_ == 0)
{
lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; size_t v_sz_3903_; lean_object* v___y_3904_; uint8_t v___y_3905_; 
lean_dec(v___y_3898_);
v___x_3900_ = lean_unsigned_to_nat(0u);
v___x_3901_ = lean_array_get_size(v_fst_3892_);
lean_inc(v_fst_3892_);
v___x_3902_ = l_Array_toSubarray___redArg(v_fst_3892_, v___x_3900_, v___x_3901_);
v_sz_3903_ = lean_array_size(v___y_3896_);
lean_inc(v___y_3896_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__1(v___y_3896_, v_fst_3892_, v_docCtx_3876_, v_snd_3894_, v___y_3896_, v_sz_3903_, v___x_3887_, v___x_3902_, v_a_3879_, v_a_3880_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_);
v___y_3904_ = _res.v0;
v___y_3905_ = _res.v1;
}
lean_dec(v_fst_3892_);
if (v___y_3905_ == 0)
{
lean_object* v___x_3906_; lean_object* v___y_3907_; uint8_t v___y_3908_; 
lean_dec(v___y_3904_);
v___x_3906_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___redArg(v___y_3896_, v_sz_3903_, v___x_3887_, v___x_3906_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_);
v___y_3907_ = _res.v0;
v___y_3908_ = _res.v1;
}
if (v___y_3908_ == 0)
{
lean_object* v___y_3909_; uint8_t v___y_3910_; 
lean_dec(v___y_3907_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___redArg(v___y_3896_, v_sz_3903_, v___x_3887_, v___x_3906_, v_a_3883_, v_a_3884_);
v___y_3909_ = _res.v0;
v___y_3910_ = _res.v1;
}
lean_dec(v___y_3896_);
if (v___y_3910_ == 0)
{
uint8_t v___x_3911_; lean_object* v___y_3912_; uint8_t v___y_3913_; 
lean_dec(v___y_3909_);
v___x_3911_ = 1;
{
struct lean_results_1 _res = l_Lean_Elab_applyAttributesOf(v_fst_3893_, v___x_3911_, v_a_3879_, v_a_3880_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_);
v___y_3912_ = _res.v0;
v___y_3913_ = _res.v1;
}
lean_dec(v_fst_3893_);
struct lean_results_1 _res = {v___y_3912_, v___y_3913_};
return _res;
}
else
{
lean_dec(v_fst_3893_);
struct lean_results_1 _res = {v___y_3909_, v___y_3910_};
return _res;
}
}
else
{
lean_dec(v___y_3896_);
lean_dec(v_fst_3893_);
struct lean_results_1 _res = {v___y_3907_, v___y_3908_};
return _res;
}
}
else
{
uint8_t v_tag_3914_; 
lean_dec(v___y_3896_);
lean_dec(v_fst_3893_);
v_tag_3914_ = 1;
struct lean_results_1 _res = {v___y_3904_, v_tag_3914_};
return _res;
}
}
else
{
lean_dec(v___y_3896_);
lean_dec(v_snd_3894_);
lean_dec(v_fst_3893_);
lean_dec(v_fst_3892_);
lean_dec_ref(v_docCtx_3876_);
struct lean_results_1 _res = {v___y_3898_, v___y_3899_};
return _res;
}
}
else
{
uint8_t v_tag_3915_; 
lean_dec(v_snd_3894_);
lean_dec(v_fst_3893_);
lean_dec(v_fst_3892_);
lean_dec_ref(v_docCtx_3876_);
v_tag_3915_ = 1;
struct lean_results_1 _res = {v___y_3896_, v_tag_3915_};
return _res;
}
}
}
else
{
uint8_t v_tag_3929_; 
lean_dec_ref(v_names_3888_);
lean_dec_ref(v_preDefs_3877_);
lean_dec_ref(v_docCtx_3876_);
v_tag_3929_ = 1;
struct lean_results_1 _res = {v___y_3889_, v_tag_3929_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Structural_structuralRecursion___boxed(lean_object* v_docCtx_3930_, lean_object* v_preDefs_3931_, lean_object* v_termMeasure_x3fs_3932_, lean_object* v_a_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_, lean_object* v_a_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_){
_start:
{
lean_object* v_res_3940_; 
{
struct lean_results_1 _res = l_Lean_Elab_Structural_structuralRecursion(v_docCtx_3930_, v_preDefs_3931_, v_termMeasure_x3fs_3932_, v_a_3933_, v_a_3934_, v_a_3935_, v_a_3936_, v_a_3937_, v_a_3938_);
v_res_3940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3940_, 0, _res.v0);
}
lean_dec(v_a_3938_);
lean_dec_ref(v_a_3937_);
lean_dec(v_a_3936_);
lean_dec_ref(v_a_3935_);
lean_dec(v_a_3934_);
lean_dec_ref(v_a_3933_);
return v_res_3940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0(size_t v_sz_3941_, size_t v_i_3942_, lean_object* v_bs_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___redArg(v_sz_3941_, v_i_3942_, v_bs_3943_, v___y_3948_, v___y_3949_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0___boxed(lean_object* v_sz_3953_, lean_object* v_i_3954_, lean_object* v_bs_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_){
_start:
{
size_t v_sz_boxed_3963_; size_t v_i_boxed_3964_; lean_object* v_res_3965_; 
v_sz_boxed_3963_ = lean_unbox_usize(v_sz_3953_);
lean_dec(v_sz_3953_);
v_i_boxed_3964_ = lean_unbox_usize(v_i_3954_);
lean_dec(v_i_3954_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Structural_structuralRecursion_spec__0(v_sz_boxed_3963_, v_i_boxed_3964_, v_bs_3955_, v___y_3956_, v___y_3957_, v___y_3958_, v___y_3959_, v___y_3960_, v___y_3961_);
v_res_3965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3965_, 0, _res.v0);
}
lean_dec(v___y_3961_);
lean_dec_ref(v___y_3960_);
lean_dec(v___y_3959_);
lean_dec_ref(v___y_3958_);
lean_dec(v___y_3957_);
lean_dec_ref(v___y_3956_);
return v_res_3965_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2(lean_object* v_as_3966_, size_t v_sz_3967_, size_t v_i_3968_, lean_object* v_b_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___redArg(v_as_3966_, v_sz_3967_, v_i_3968_, v_b_3969_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2___boxed(lean_object* v_as_3979_, lean_object* v_sz_3980_, lean_object* v_i_3981_, lean_object* v_b_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_){
_start:
{
size_t v_sz_boxed_3990_; size_t v_i_boxed_3991_; lean_object* v_res_3992_; 
v_sz_boxed_3990_ = lean_unbox_usize(v_sz_3980_);
lean_dec(v_sz_3980_);
v_i_boxed_3991_ = lean_unbox_usize(v_i_3981_);
lean_dec(v_i_3981_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__2(v_as_3979_, v_sz_boxed_3990_, v_i_boxed_3991_, v_b_3982_, v___y_3983_, v___y_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_);
v_res_3992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3992_, 0, _res.v0);
}
lean_dec(v___y_3988_);
lean_dec_ref(v___y_3987_);
lean_dec(v___y_3986_);
lean_dec_ref(v___y_3985_);
lean_dec(v___y_3984_);
lean_dec_ref(v___y_3983_);
lean_dec_ref(v_as_3979_);
return v_res_3992_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3(lean_object* v_as_3993_, size_t v_sz_3994_, size_t v_i_3995_, lean_object* v_b_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___redArg(v_as_3993_, v_sz_3994_, v_i_3995_, v_b_3996_, v___y_4001_, v___y_4002_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3___boxed(lean_object* v_as_4006_, lean_object* v_sz_4007_, lean_object* v_i_4008_, lean_object* v_b_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_){
_start:
{
size_t v_sz_boxed_4017_; size_t v_i_boxed_4018_; lean_object* v_res_4019_; 
v_sz_boxed_4017_ = lean_unbox_usize(v_sz_4007_);
lean_dec(v_sz_4007_);
v_i_boxed_4018_ = lean_unbox_usize(v_i_4008_);
lean_dec(v_i_4008_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__3(v_as_4006_, v_sz_boxed_4017_, v_i_boxed_4018_, v_b_4009_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_);
v_res_4019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4019_, 0, _res.v0);
}
lean_dec(v___y_4015_);
lean_dec_ref(v___y_4014_);
lean_dec(v___y_4013_);
lean_dec_ref(v___y_4012_);
lean_dec(v___y_4011_);
lean_dec_ref(v___y_4010_);
lean_dec_ref(v_as_4006_);
return v_res_4019_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4(lean_object* v_as_4020_, size_t v_sz_4021_, size_t v_i_4022_, lean_object* v_b_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___redArg(v_as_4020_, v_sz_4021_, v_i_4022_, v_b_4023_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4___boxed(lean_object* v_as_4033_, lean_object* v_sz_4034_, lean_object* v_i_4035_, lean_object* v_b_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_){
_start:
{
size_t v_sz_boxed_4044_; size_t v_i_boxed_4045_; lean_object* v_res_4046_; 
v_sz_boxed_4044_ = lean_unbox_usize(v_sz_4034_);
lean_dec(v_sz_4034_);
v_i_boxed_4045_ = lean_unbox_usize(v_i_4035_);
lean_dec(v_i_4035_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Structural_structuralRecursion_spec__4(v_as_4033_, v_sz_boxed_4044_, v_i_boxed_4045_, v_b_4036_, v___y_4037_, v___y_4038_, v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_);
v_res_4046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4046_, 0, _res.v0);
}
lean_dec(v___y_4042_);
lean_dec_ref(v___y_4041_);
lean_dec(v___y_4040_);
lean_dec_ref(v___y_4039_);
lean_dec(v___y_4038_);
lean_dec_ref(v___y_4037_);
lean_dec_ref(v_as_4033_);
return v_res_4046_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Mutual(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_Preprocess(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_BRecOn(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_IndPred(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_Eqns(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_SmartUnfolding(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_IndPredBelow(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_Structural_Main(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_Mutual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_Preprocess(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_BRecOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_IndPred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_SmartUnfolding(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_IndPredBelow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_Structural_Main(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_Mutual(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_Preprocess(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_BRecOn(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_IndPred(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_Eqns(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_Structural_SmartUnfolding(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_TryThis(uint8_t builtin);
lean_object* initialize_Lean_Meta_IndPredBelow(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_Structural_Main(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_Mutual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_FindRecArg(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_Preprocess(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_BRecOn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_IndPred(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_Eqns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_Structural_SmartUnfolding(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_TryThis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_IndPredBelow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_Structural_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_Structural_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_Structural_Main(builtin);
}
#ifdef __cplusplus
}
#endif
