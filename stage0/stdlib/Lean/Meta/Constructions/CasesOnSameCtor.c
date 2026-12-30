// Lean compiler output
// Module: Lean.Meta.Constructions.CasesOnSameCtor
// Imports: public import Lean.Meta.Basic import Lean.Meta.CompletionName import Lean.Meta.Constructions.CtorIdx import Lean.Meta.Constructions.CtorElim import Lean.Elab.App import Lean.Meta.SameCtorUtils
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_withNewEqs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Pi_instInhabited___redArg___lam__0(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCtorIdxName(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset_exclusive_no_dec(lean_object*, size_t, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_withSharedCtorIndices___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
struct lean_results_1 l_Lean_Meta_inferArgumentTypesN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Cases_unifyEqs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_elabAsElim;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_EnvExtension_asyncMayModify___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_Meta_Match_Extension_addMatcherInfo(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_setInlineAttribute(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_compileDecl(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConstructorElimName(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
lean_object* l_Lean_Meta_markMatcherLike(lean_object*, lean_object*);
lean_object* l_Lean_markAuxRecursor(lean_object*, lean_object*);
lean_object* l_Lean_Meta_addToCompletionBlackList(lean_object*, lean_object*);
lean_object* l_Lean_addProtected(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13(lean_object*);
static const lean_closure_object l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___closed__0 = (const lean_object*)&l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "alt"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2___boxed(lean_object**);
static const lean_string_object l_Lean_mkCasesOnSameCtorHet___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "motive"};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___closed__0 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCasesOnSameCtorHet___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 10, 150, 230, 97, 79, 179, 234)}};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5___boxed(lean_object**);
static const lean_ctor_object l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__7(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Cannot add attribute `["};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` to declaration `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` because it is not from the present async context"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__6 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__6_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` because it is in an imported module"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkCasesOnSameCtorHet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Meta.Constructions.CasesOnSameCtor"};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___closed__0 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___closed__0_value;
static const lean_string_object l_Lean_mkCasesOnSameCtorHet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.mkCasesOnSameCtorHet"};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___closed__1 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___closed__1_value;
static const lean_string_object l_Lean_mkCasesOnSameCtorHet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "unexpected universe levels on `casesOn`"};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___closed__2 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___closed__2_value;
static lean_once_cell_t l_Lean_mkCasesOnSameCtorHet___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnSameCtorHet___closed__3;
static const lean_string_object l_Lean_mkCasesOnSameCtorHet___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___closed__4 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___closed__4_value;
static lean_once_cell_t l_Lean_mkCasesOnSameCtorHet___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnSameCtorHet___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "could not apply "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " to close\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(87, 186, 243, 194, 96, 12, 218, 7)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "unifyEqns\? unexpectedly closed goal"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkCasesOnSameCtor___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnSameCtor___lam__3___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1 = (const lean_object*)&l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11___boxed(lean_object**);
static const lean_string_object l_Lean_mkCasesOnSameCtor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "het"};
static const lean_object* l_Lean_mkCasesOnSameCtor___closed__0 = (const lean_object*)&l_Lean_mkCasesOnSameCtor___closed__0_value;
static const lean_ctor_object l_Lean_mkCasesOnSameCtor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCasesOnSameCtor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 194, 63, 63, 137, 239, 65, 92)}};
static const lean_object* l_Lean_mkCasesOnSameCtor___closed__1 = (const lean_object*)&l_Lean_mkCasesOnSameCtor___closed__1_value;
static const lean_string_object l_Lean_mkCasesOnSameCtor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean.mkCasesOnSameCtor"};
static const lean_object* l_Lean_mkCasesOnSameCtor___closed__2 = (const lean_object*)&l_Lean_mkCasesOnSameCtor___closed__2_value;
static lean_once_cell_t l_Lean_mkCasesOnSameCtor___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnSameCtor___closed__3;
static lean_once_cell_t l_Lean_mkCasesOnSameCtor___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnSameCtor___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_9_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_9_);
lean_dec_ref(v___x_9_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(lean_object* v_type_19_, lean_object* v_k_20_, uint8_t v_cleanupAnnotations_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___f_27_; uint8_t v___x_28_; lean_object* v___x_29_; lean_object* v___y_30_; uint8_t v___y_31_; 
v___f_27_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_27_, 0, v_k_20_);
v___x_28_ = 0;
v___x_29_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_28_, v___x_29_, v_type_19_, v___f_27_, v_cleanupAnnotations_21_, v___x_28_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v___y_30_ = _res.v0;
v___y_31_ = _res.v1;
}
if (v___y_31_ == 0)
{
uint8_t v_tag_32_; 
v_tag_32_ = 0;
struct lean_results_1 _res = {v___y_30_, v_tag_32_};
return _res;
}
else
{
uint8_t v_tag_33_; 
v_tag_33_ = 1;
struct lean_results_1 _res = {v___y_30_, v_tag_33_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___boxed(lean_object* v_type_34_, lean_object* v_k_35_, lean_object* v_cleanupAnnotations_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_42_; lean_object* v_res_43_; 
v_cleanupAnnotations_boxed_42_ = lean_unbox(v_cleanupAnnotations_36_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_type_34_, v_k_35_, v_cleanupAnnotations_boxed_42_, v___y_37_, v___y_38_, v___y_39_, v___y_40_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
return v_res_43_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3(lean_object* v_00_u03b1_44_, lean_object* v_type_45_, lean_object* v_k_46_, uint8_t v_cleanupAnnotations_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_type_45_, v_k_46_, v_cleanupAnnotations_47_, v___y_48_, v___y_49_, v___y_50_, v___y_51_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___boxed(lean_object* v_00_u03b1_55_, lean_object* v_type_56_, lean_object* v_k_57_, lean_object* v_cleanupAnnotations_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_64_; lean_object* v_res_65_; 
v_cleanupAnnotations_boxed_64_ = lean_unbox(v_cleanupAnnotations_58_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3(v_00_u03b1_55_, v_type_56_, v_k_57_, v_cleanupAnnotations_boxed_64_, v___y_59_, v___y_60_, v___y_61_, v___y_62_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
lean_dec(v___y_60_);
lean_dec_ref(v___y_59_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0(lean_object* v_k_66_, lean_object* v_b_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v___x_73_; 
lean_inc(v___y_71_);
lean_inc_ref(v___y_70_);
lean_inc(v___y_69_);
lean_inc_ref(v___y_68_);
v___x_73_ = lean_apply_6(v_k_66_, v_b_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_73_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_73_);
lean_dec_ref(v___x_73_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0___boxed(lean_object* v_k_74_, lean_object* v_b_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
lean_object* v_res_81_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0(v_k_74_, v_b_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
v_res_81_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_81_, 0, _res.v0);
}
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
return v_res_81_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(lean_object* v_name_82_, uint8_t v_bi_83_, lean_object* v_type_84_, lean_object* v_k_85_, uint8_t v_kind_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v___f_92_; lean_object* v___y_93_; uint8_t v___y_94_; 
v___f_92_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_92_, 0, v_k_85_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_82_, v_bi_83_, v_type_84_, v___f_92_, v_kind_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
if (v___y_94_ == 0)
{
uint8_t v_tag_95_; 
v_tag_95_ = 0;
struct lean_results_1 _res = {v___y_93_, v_tag_95_};
return _res;
}
else
{
uint8_t v_tag_96_; 
v_tag_96_ = 1;
struct lean_results_1 _res = {v___y_93_, v_tag_96_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___boxed(lean_object* v_name_97_, lean_object* v_bi_98_, lean_object* v_type_99_, lean_object* v_k_100_, lean_object* v_kind_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_){
_start:
{
uint8_t v_bi_boxed_107_; uint8_t v_kind_boxed_108_; lean_object* v_res_109_; 
v_bi_boxed_107_ = lean_unbox(v_bi_98_);
v_kind_boxed_108_ = lean_unbox(v_kind_101_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_name_97_, v_bi_boxed_107_, v_type_99_, v_k_100_, v_kind_boxed_108_, v___y_102_, v___y_103_, v___y_104_, v___y_105_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
return v_res_109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8(lean_object* v_00_u03b1_110_, lean_object* v_name_111_, uint8_t v_bi_112_, lean_object* v_type_113_, lean_object* v_k_114_, uint8_t v_kind_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_name_111_, v_bi_112_, v_type_113_, v_k_114_, v_kind_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___boxed(lean_object* v_00_u03b1_123_, lean_object* v_name_124_, lean_object* v_bi_125_, lean_object* v_type_126_, lean_object* v_k_127_, lean_object* v_kind_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_){
_start:
{
uint8_t v_bi_boxed_134_; uint8_t v_kind_boxed_135_; lean_object* v_res_136_; 
v_bi_boxed_134_ = lean_unbox(v_bi_125_);
v_kind_boxed_135_ = lean_unbox(v_kind_128_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8(v_00_u03b1_123_, v_name_124_, v_bi_boxed_134_, v_type_126_, v_k_127_, v_kind_boxed_135_, v___y_129_, v___y_130_, v___y_131_, v___y_132_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
return v_res_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(lean_object* v_type_137_, lean_object* v_maxFVars_x3f_138_, lean_object* v_k_139_, uint8_t v_cleanupAnnotations_140_, uint8_t v_whnfType_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v___f_147_; lean_object* v___y_148_; uint8_t v___y_149_; 
v___f_147_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_147_, 0, v_k_139_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_137_, v_maxFVars_x3f_138_, v___f_147_, v_cleanupAnnotations_140_, v_whnfType_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_);
v___y_148_ = _res.v0;
v___y_149_ = _res.v1;
}
if (v___y_149_ == 0)
{
uint8_t v_tag_150_; 
v_tag_150_ = 0;
struct lean_results_1 _res = {v___y_148_, v_tag_150_};
return _res;
}
else
{
uint8_t v_tag_151_; 
v_tag_151_ = 1;
struct lean_results_1 _res = {v___y_148_, v_tag_151_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___boxed(lean_object* v_type_152_, lean_object* v_maxFVars_x3f_153_, lean_object* v_k_154_, lean_object* v_cleanupAnnotations_155_, lean_object* v_whnfType_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_162_; uint8_t v_whnfType_boxed_163_; lean_object* v_res_164_; 
v_cleanupAnnotations_boxed_162_ = lean_unbox(v_cleanupAnnotations_155_);
v_whnfType_boxed_163_ = lean_unbox(v_whnfType_156_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_152_, v_maxFVars_x3f_153_, v_k_154_, v_cleanupAnnotations_boxed_162_, v_whnfType_boxed_163_, v___y_157_, v___y_158_, v___y_159_, v___y_160_);
v_res_164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_164_, 0, _res.v0);
}
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
return v_res_164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9(lean_object* v_00_u03b1_165_, lean_object* v_type_166_, lean_object* v_maxFVars_x3f_167_, lean_object* v_k_168_, uint8_t v_cleanupAnnotations_169_, uint8_t v_whnfType_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_166_, v_maxFVars_x3f_167_, v_k_168_, v_cleanupAnnotations_169_, v_whnfType_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___boxed(lean_object* v_00_u03b1_178_, lean_object* v_type_179_, lean_object* v_maxFVars_x3f_180_, lean_object* v_k_181_, lean_object* v_cleanupAnnotations_182_, lean_object* v_whnfType_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_189_; uint8_t v_whnfType_boxed_190_; lean_object* v_res_191_; 
v_cleanupAnnotations_boxed_189_ = lean_unbox(v_cleanupAnnotations_182_);
v_whnfType_boxed_190_ = lean_unbox(v_whnfType_183_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9(v_00_u03b1_178_, v_type_179_, v_maxFVars_x3f_180_, v_k_181_, v_cleanupAnnotations_boxed_189_, v_whnfType_boxed_190_, v___y_184_, v___y_185_, v___y_186_, v___y_187_);
v_res_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_191_, 0, _res.v0);
}
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
return v_res_191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(lean_object* v_name_192_, lean_object* v_levelParams_193_, lean_object* v_type_194_, lean_object* v_value_195_, lean_object* v_hints_196_, lean_object* v___y_197_){
_start:
{
lean_object* v___x_199_; uint8_t v___y_201_; lean_object* v_env_209_; uint8_t v___x_210_; 
v___x_199_ = lean_st_ref_get(v___y_197_);
v_env_209_ = lean_ctor_get(v___x_199_, 0);
lean_inc_ref_n(v_env_209_, 2);
lean_dec(v___x_199_);
v___x_210_ = l_Lean_Environment_hasUnsafe(v_env_209_, v_type_194_);
if (v___x_210_ == 0)
{
uint8_t v___x_211_; 
v___x_211_ = l_Lean_Environment_hasUnsafe(v_env_209_, v_value_195_);
if (v___x_211_ == 0)
{
uint8_t v___x_212_; 
v___x_212_ = 1;
v___y_201_ = v___x_212_;
goto v___jp_200_;
}
else
{
goto v___jp_207_;
}
}
else
{
lean_dec_ref(v_env_209_);
goto v___jp_207_;
}
v___jp_200_:
{
lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v_tag_206_; 
lean_inc(v_name_192_);
v___x_202_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_202_, 0, v_name_192_);
lean_ctor_set(v___x_202_, 1, v_levelParams_193_);
lean_ctor_set(v___x_202_, 2, v_type_194_);
v___x_203_ = lean_box(0);
v___x_204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_204_, 0, v_name_192_);
lean_ctor_set(v___x_204_, 1, v___x_203_);
v___x_205_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_205_, 0, v___x_202_);
lean_ctor_set(v___x_205_, 1, v_value_195_);
lean_ctor_set(v___x_205_, 2, v_hints_196_);
lean_ctor_set(v___x_205_, 3, v___x_204_);
lean_ctor_set_uint8(v___x_205_, sizeof(void*)*4, v___y_201_);
v_tag_206_ = 0;
struct lean_results_1 _res = {v___x_205_, v_tag_206_};
return _res;
}
v___jp_207_:
{
uint8_t v___x_208_; 
v___x_208_ = 0;
v___y_201_ = v___x_208_;
goto v___jp_200_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg___boxed(lean_object* v_name_213_, lean_object* v_levelParams_214_, lean_object* v_type_215_, lean_object* v_value_216_, lean_object* v_hints_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
lean_object* v_res_220_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_name_213_, v_levelParams_214_, v_type_215_, v_value_216_, v_hints_217_, v___y_218_);
v_res_220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_220_, 0, _res.v0);
}
lean_dec(v___y_218_);
return v_res_220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10(lean_object* v_name_221_, lean_object* v_levelParams_222_, lean_object* v_type_223_, lean_object* v_value_224_, lean_object* v_hints_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_name_221_, v_levelParams_222_, v_type_223_, v_value_224_, v_hints_225_, v___y_229_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___boxed(lean_object* v_name_233_, lean_object* v_levelParams_234_, lean_object* v_type_235_, lean_object* v_value_236_, lean_object* v_hints_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v_res_243_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10(v_name_233_, v_levelParams_234_, v_type_235_, v_value_236_, v_hints_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
return v_res_243_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0(void){
_start:
{
lean_object* v___x_244_; 
v___x_244_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_244_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1(void){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_245_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_246_, 0, v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg(){
_start:
{
lean_object* v___x_248_; 
v___x_248_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1);
return v___x_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___boxed(lean_object* v___dummy_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg();
return v_res_250_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0(void){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg();
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13(lean_object* v_00_u03b2_252_){
_start:
{
lean_object* v___x_253_; 
v___x_253_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0);
return v___x_253_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(lean_object* v_msg_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v___f_261_; lean_object* v___x_16050__overap_262_; lean_object* v___x_263_; 
v___f_261_ = ((lean_object*)(l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___closed__0));
v___x_16050__overap_262_ = lean_panic_fn_borrowed(v___f_261_, v_msg_255_);
lean_inc(v___y_259_);
lean_inc_ref(v___y_258_);
lean_inc(v___y_257_);
lean_inc_ref(v___y_256_);
v___x_263_ = lean_apply_5(v___x_16050__overap_262_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_263_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_263_);
lean_dec_ref(v___x_263_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___boxed(lean_object* v_msg_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_){
_start:
{
lean_object* v_res_270_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v_msg_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
return v_res_270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(lean_object* v_name_271_, lean_object* v_type_272_, lean_object* v_k_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
uint8_t v___x_279_; uint8_t v___x_280_; 
v___x_279_ = 0;
v___x_280_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_name_271_, v___x_279_, v_type_272_, v_k_273_, v___x_280_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___boxed(lean_object* v_name_283_, lean_object* v_type_284_, lean_object* v_k_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v_res_291_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_name_283_, v_type_284_, v_k_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
v_res_291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_291_, 0, _res.v0);
}
lean_dec(v___y_289_);
lean_dec_ref(v___y_288_);
lean_dec(v___y_287_);
lean_dec_ref(v___y_286_);
return v_res_291_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1(lean_object* v___x_292_, lean_object* v_ism2_293_, lean_object* v_motive_294_, uint8_t v___x_295_, uint8_t v___x_296_, uint8_t v___x_297_, lean_object* v_a_298_, lean_object* v___f_299_, lean_object* v_zs1_300_, lean_object* v_val_301_, lean_object* v___x_302_, lean_object* v_indName_303_, lean_object* v_v_304_, lean_object* v___x_305_, lean_object* v_params_306_, lean_object* v___x_307_, lean_object* v_h_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___y_316_; uint8_t v___y_317_; 
v___x_314_ = l_Array_append___redArg(v___x_292_, v_ism2_293_);
v___x_315_ = l_Lean_mkAppN(v_motive_294_, v___x_314_);
lean_dec_ref(v___x_314_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_ism2_293_, v___x_315_, v___x_295_, v___x_296_, v___x_295_, v___x_296_, v___x_297_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
lean_object* v___y_318_; uint8_t v___y_319_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_298_, v___f_299_, v___x_295_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
if (v___y_319_ == 0)
{
lean_object* v___y_321_; lean_object* v___x_325_; uint8_t v___x_326_; 
v___x_325_ = l_Lean_InductiveVal_numCtors(v_val_301_);
v___x_326_ = lean_nat_dec_eq(v___x_325_, v___x_302_);
lean_dec(v___x_325_);
if (v___x_326_ == 0)
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
lean_dec(v___x_307_);
v___x_327_ = l_Lean_mkConstructorElimName(v_indName_303_, v_v_304_);
v___x_328_ = l_Lean_mkConst(v___x_327_, v___x_305_);
v___x_329_ = lean_mk_empty_array_with_capacity(v___x_302_);
v___x_330_ = lean_array_push(v___x_329_, v___y_316_);
v___x_331_ = l_Array_append___redArg(v_params_306_, v___x_330_);
lean_dec_ref(v___x_330_);
v___x_332_ = l_Array_append___redArg(v___x_331_, v_ism2_293_);
v___x_333_ = lean_unsigned_to_nat(2u);
v___x_334_ = lean_mk_empty_array_with_capacity(v___x_333_);
lean_inc_ref(v_h_308_);
v___x_335_ = lean_array_push(v___x_334_, v_h_308_);
v___x_336_ = lean_array_push(v___x_335_, v___y_318_);
v___x_337_ = l_Array_append___redArg(v___x_332_, v___x_336_);
lean_dec_ref(v___x_336_);
v___x_338_ = l_Lean_mkAppN(v___x_328_, v___x_337_);
lean_dec_ref(v___x_337_);
v___y_321_ = v___x_338_;
goto v___jp_320_;
}
else
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; 
lean_dec(v_v_304_);
lean_dec(v_indName_303_);
v___x_339_ = l_Lean_mkConst(v___x_307_, v___x_305_);
v___x_340_ = lean_mk_empty_array_with_capacity(v___x_302_);
lean_inc_ref(v___x_340_);
v___x_341_ = lean_array_push(v___x_340_, v___y_316_);
v___x_342_ = l_Array_append___redArg(v_params_306_, v___x_341_);
lean_dec_ref(v___x_341_);
v___x_343_ = l_Array_append___redArg(v___x_342_, v_ism2_293_);
v___x_344_ = lean_array_push(v___x_340_, v___y_318_);
v___x_345_ = l_Array_append___redArg(v___x_343_, v___x_344_);
lean_dec_ref(v___x_344_);
v___x_346_ = l_Lean_mkAppN(v___x_339_, v___x_345_);
lean_dec_ref(v___x_345_);
v___y_321_ = v___x_346_;
goto v___jp_320_;
}
v___jp_320_:
{
lean_object* v___x_322_; lean_object* v___y_323_; uint8_t v___y_324_; 
v___x_322_ = lean_array_push(v_zs1_300_, v_h_308_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_322_, v___y_321_, v___x_295_, v___x_296_, v___x_295_, v___x_296_, v___x_297_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
lean_dec_ref(v___x_322_);
struct lean_results_1 _res = {v___y_323_, v___y_324_};
return _res;
}
}
else
{
lean_dec(v___y_316_);
lean_dec_ref(v_h_308_);
lean_dec(v___x_307_);
lean_dec_ref(v_params_306_);
lean_dec(v___x_305_);
lean_dec(v_v_304_);
lean_dec(v_indName_303_);
lean_dec_ref(v_zs1_300_);
struct lean_results_1 _res = {v___y_318_, v___y_319_};
return _res;
}
}
else
{
lean_dec_ref(v_h_308_);
lean_dec(v___x_307_);
lean_dec_ref(v_params_306_);
lean_dec(v___x_305_);
lean_dec(v_v_304_);
lean_dec(v_indName_303_);
lean_dec_ref(v_zs1_300_);
lean_dec_ref(v___f_299_);
lean_dec_ref(v_a_298_);
struct lean_results_1 _res = {v___y_316_, v___y_317_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_347_ = _args[0];
lean_object* v_ism2_348_ = _args[1];
lean_object* v_motive_349_ = _args[2];
lean_object* v___x_350_ = _args[3];
lean_object* v___x_351_ = _args[4];
lean_object* v___x_352_ = _args[5];
lean_object* v_a_353_ = _args[6];
lean_object* v___f_354_ = _args[7];
lean_object* v_zs1_355_ = _args[8];
lean_object* v_val_356_ = _args[9];
lean_object* v___x_357_ = _args[10];
lean_object* v_indName_358_ = _args[11];
lean_object* v_v_359_ = _args[12];
lean_object* v___x_360_ = _args[13];
lean_object* v_params_361_ = _args[14];
lean_object* v___x_362_ = _args[15];
lean_object* v_h_363_ = _args[16];
lean_object* v___y_364_ = _args[17];
lean_object* v___y_365_ = _args[18];
lean_object* v___y_366_ = _args[19];
lean_object* v___y_367_ = _args[20];
lean_object* v___y_368_ = _args[21];
_start:
{
uint8_t v___x_20233__boxed_369_; uint8_t v___x_20234__boxed_370_; uint8_t v___x_20235__boxed_371_; lean_object* v_res_372_; 
v___x_20233__boxed_369_ = lean_unbox(v___x_350_);
v___x_20234__boxed_370_ = lean_unbox(v___x_351_);
v___x_20235__boxed_371_ = lean_unbox(v___x_352_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1(v___x_347_, v_ism2_348_, v_motive_349_, v___x_20233__boxed_369_, v___x_20234__boxed_370_, v___x_20235__boxed_371_, v_a_353_, v___f_354_, v_zs1_355_, v_val_356_, v___x_357_, v_indName_358_, v_v_359_, v___x_360_, v_params_361_, v___x_362_, v_h_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec(v___x_357_);
lean_dec_ref(v_val_356_);
lean_dec_ref(v_ism2_348_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0(lean_object* v___x_373_, lean_object* v_alts_374_, lean_object* v___x_375_, lean_object* v_zs1_376_, uint8_t v___x_377_, uint8_t v___x_378_, uint8_t v___x_379_, lean_object* v_zs2_380_, lean_object* v_x_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_387_ = lean_array_get_borrowed(v___x_373_, v_alts_374_, v___x_375_);
v___x_388_ = l_Array_append___redArg(v_zs1_376_, v_zs2_380_);
lean_inc(v___x_387_);
v___x_389_ = l_Lean_mkAppN(v___x_387_, v___x_388_);
lean_dec_ref(v___x_388_);
return l_Lean_Meta_mkLambdaFVars(v_zs2_380_, v___x_389_, v___x_377_, v___x_378_, v___x_377_, v___x_378_, v___x_379_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0___boxed(lean_object* v___x_392_, lean_object* v_alts_393_, lean_object* v___x_394_, lean_object* v_zs1_395_, lean_object* v___x_396_, lean_object* v___x_397_, lean_object* v___x_398_, lean_object* v_zs2_399_, lean_object* v_x_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
uint8_t v___x_20347__boxed_406_; uint8_t v___x_20348__boxed_407_; uint8_t v___x_20349__boxed_408_; lean_object* v_res_409_; 
v___x_20347__boxed_406_ = lean_unbox(v___x_396_);
v___x_20348__boxed_407_ = lean_unbox(v___x_397_);
v___x_20349__boxed_408_ = lean_unbox(v___x_398_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0(v___x_392_, v_alts_393_, v___x_394_, v_zs1_395_, v___x_20347__boxed_406_, v___x_20348__boxed_407_, v___x_20349__boxed_408_, v_zs2_399_, v_x_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec_ref(v_x_400_);
lean_dec_ref(v_zs2_399_);
lean_dec(v___x_394_);
lean_dec_ref(v_alts_393_);
lean_dec_ref(v___x_392_);
return v_res_409_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_416_ = lean_box(0);
v___x_417_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3));
v___x_418_ = l_Lean_mkConst(v___x_417_, v___x_416_);
return v___x_418_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2(lean_object* v___x_421_, lean_object* v_alts_422_, lean_object* v___x_423_, uint8_t v___x_424_, uint8_t v___x_425_, uint8_t v___x_426_, lean_object* v___x_427_, lean_object* v___x_428_, lean_object* v_ism2_429_, lean_object* v_motive_430_, lean_object* v_a_431_, lean_object* v_val_432_, lean_object* v___x_433_, lean_object* v_indName_434_, lean_object* v_v_435_, lean_object* v___x_436_, lean_object* v_params_437_, lean_object* v___x_438_, lean_object* v___x_439_, lean_object* v___x_440_, lean_object* v_zs1_441_, lean_object* v_ctorRet1_442_, lean_object* v___y_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___f_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_448_ = lean_box(v___x_424_);
v___x_449_ = lean_box(v___x_425_);
v___x_450_ = lean_box(v___x_426_);
lean_inc_ref(v_zs1_441_);
lean_inc(v___x_423_);
v___f_451_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0___boxed), 14, 7);
lean_closure_set(v___f_451_, 0, v___x_421_);
lean_closure_set(v___f_451_, 1, v_alts_422_);
lean_closure_set(v___f_451_, 2, v___x_423_);
lean_closure_set(v___f_451_, 3, v_zs1_441_);
lean_closure_set(v___f_451_, 4, v___x_448_);
lean_closure_set(v___f_451_, 5, v___x_449_);
lean_closure_set(v___f_451_, 6, v___x_450_);
v___x_452_ = l_Lean_mkAppN(v___x_427_, v_zs1_441_);
v___x_453_ = lean_whnf(v_ctorRet1_442_, v___y_443_, v___y_444_, v___y_445_, v___y_446_);
if (lean_ptr_tag(v___x_453_) == 0)
{
lean_object* v_a_454_; lean_object* v___y_456_; uint8_t v___x_475_; 
v_a_454_ = lean_ctor_get(v___x_453_, 0);
lean_inc(v_a_454_);
lean_dec_ref_known(v___x_453_, 1);
v___x_475_ = l_Lean_Expr_isApp(v_a_454_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; 
lean_dec(v_a_454_);
v___x_476_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
v___y_456_ = v___x_476_;
goto v___jp_455_;
}
else
{
lean_object* v___x_477_; lean_object* v___x_478_; 
v___x_477_ = l_Lean_Expr_getAppNumArgs(v_a_454_);
v___x_478_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_477_, v_a_454_);
lean_dec(v_a_454_);
lean_dec(v___x_477_);
v___y_456_ = v___x_478_;
goto v___jp_455_;
}
v___jp_455_:
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___f_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_457_ = lean_array_get_size(v___y_456_);
v___x_458_ = l_Array_toSubarray___redArg(v___y_456_, v___x_428_, v___x_457_);
v___x_459_ = l_Subarray_copy___redArg(v___x_458_);
v___x_460_ = lean_array_push(v___x_459_, v___x_452_);
v___x_461_ = lean_box(v___x_424_);
v___x_462_ = lean_box(v___x_425_);
v___x_463_ = lean_box(v___x_426_);
lean_inc(v___x_433_);
v___f_464_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1___boxed), 22, 16);
lean_closure_set(v___f_464_, 0, v___x_460_);
lean_closure_set(v___f_464_, 1, v_ism2_429_);
lean_closure_set(v___f_464_, 2, v_motive_430_);
lean_closure_set(v___f_464_, 3, v___x_461_);
lean_closure_set(v___f_464_, 4, v___x_462_);
lean_closure_set(v___f_464_, 5, v___x_463_);
lean_closure_set(v___f_464_, 6, v_a_431_);
lean_closure_set(v___f_464_, 7, v___f_451_);
lean_closure_set(v___f_464_, 8, v_zs1_441_);
lean_closure_set(v___f_464_, 9, v_val_432_);
lean_closure_set(v___f_464_, 10, v___x_433_);
lean_closure_set(v___f_464_, 11, v_indName_434_);
lean_closure_set(v___f_464_, 12, v_v_435_);
lean_closure_set(v___f_464_, 13, v___x_436_);
lean_closure_set(v___f_464_, 14, v_params_437_);
lean_closure_set(v___f_464_, 15, v___x_438_);
v___x_465_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1));
v___x_466_ = l_Lean_Level_ofNat(v___x_433_);
lean_dec(v___x_433_);
v___x_467_ = lean_box(0);
v___x_468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_468_, 0, v___x_466_);
lean_ctor_set(v___x_468_, 1, v___x_467_);
v___x_469_ = l_Lean_mkConst(v___x_465_, v___x_468_);
v___x_470_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4);
v___x_471_ = l_Lean_mkRawNatLit(v___x_423_);
v___x_472_ = l_Lean_mkApp3(v___x_469_, v___x_470_, v___x_439_, v___x_471_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_440_, v___x_472_, v___f_464_, v___y_443_, v___y_444_, v___y_445_, v___y_446_);
}
}
else
{
lean_dec_ref(v___x_452_);
lean_dec_ref(v___f_451_);
lean_dec_ref(v_zs1_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_439_);
lean_dec(v___x_438_);
lean_dec_ref(v_params_437_);
lean_dec(v___x_436_);
lean_dec(v_v_435_);
lean_dec(v_indName_434_);
lean_dec(v___x_433_);
lean_dec_ref(v_val_432_);
lean_dec_ref(v_a_431_);
lean_dec_ref(v_motive_430_);
lean_dec_ref(v_ism2_429_);
lean_dec(v___x_428_);
lean_dec(v___x_423_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_453_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_453_);
lean_dec_ref(v___x_453_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_479_ = _args[0];
lean_object* v_alts_480_ = _args[1];
lean_object* v___x_481_ = _args[2];
lean_object* v___x_482_ = _args[3];
lean_object* v___x_483_ = _args[4];
lean_object* v___x_484_ = _args[5];
lean_object* v___x_485_ = _args[6];
lean_object* v___x_486_ = _args[7];
lean_object* v_ism2_487_ = _args[8];
lean_object* v_motive_488_ = _args[9];
lean_object* v_a_489_ = _args[10];
lean_object* v_val_490_ = _args[11];
lean_object* v___x_491_ = _args[12];
lean_object* v_indName_492_ = _args[13];
lean_object* v_v_493_ = _args[14];
lean_object* v___x_494_ = _args[15];
lean_object* v_params_495_ = _args[16];
lean_object* v___x_496_ = _args[17];
lean_object* v___x_497_ = _args[18];
lean_object* v___x_498_ = _args[19];
lean_object* v_zs1_499_ = _args[20];
lean_object* v_ctorRet1_500_ = _args[21];
lean_object* v___y_501_ = _args[22];
lean_object* v___y_502_ = _args[23];
lean_object* v___y_503_ = _args[24];
lean_object* v___y_504_ = _args[25];
lean_object* v___y_505_ = _args[26];
_start:
{
uint8_t v___x_20414__boxed_506_; uint8_t v___x_20415__boxed_507_; uint8_t v___x_20416__boxed_508_; lean_object* v_res_509_; 
v___x_20414__boxed_506_ = lean_unbox(v___x_482_);
v___x_20415__boxed_507_ = lean_unbox(v___x_483_);
v___x_20416__boxed_508_ = lean_unbox(v___x_484_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2(v___x_479_, v_alts_480_, v___x_481_, v___x_20414__boxed_506_, v___x_20415__boxed_507_, v___x_20416__boxed_508_, v___x_485_, v___x_486_, v_ism2_487_, v_motive_488_, v_a_489_, v_val_490_, v___x_491_, v_indName_492_, v_v_493_, v___x_494_, v_params_495_, v___x_496_, v___x_497_, v___x_498_, v_zs1_499_, v_ctorRet1_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_);
v_res_509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_509_, 0, _res.v0);
}
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
return v_res_509_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(lean_object* v_tail_513_, lean_object* v_params_514_, lean_object* v_alts_515_, lean_object* v___x_516_, lean_object* v_ism2_517_, lean_object* v_motive_518_, lean_object* v_val_519_, lean_object* v_indName_520_, lean_object* v___x_521_, lean_object* v___x_522_, lean_object* v___x_523_, size_t v_sz_524_, size_t v_i_525_, lean_object* v_bs_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_){
_start:
{
uint8_t v___x_532_; 
v___x_532_ = lean_usize_dec_lt(v_i_525_, v_sz_524_);
if (v___x_532_ == 0)
{
uint8_t v_tag_533_; 
lean_dec_ref(v___x_523_);
lean_dec(v___x_522_);
lean_dec(v___x_521_);
lean_dec(v_indName_520_);
lean_dec_ref(v_val_519_);
lean_dec_ref(v_motive_518_);
lean_dec_ref(v_ism2_517_);
lean_dec(v___x_516_);
lean_dec_ref(v_alts_515_);
lean_dec_ref(v_params_514_);
lean_dec(v_tail_513_);
v_tag_533_ = 0;
struct lean_results_1 _res = {v_bs_526_, v_tag_533_};
return _res;
}
else
{
lean_object* v___x_534_; uint8_t v___x_535_; uint8_t v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v_v_539_; lean_object* v___x_540_; lean_object* v_bs_x27_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_534_ = l_Lean_instInhabitedExpr;
v___x_535_ = 0;
v___x_536_ = 1;
v___x_537_ = lean_unsigned_to_nat(1u);
v___x_538_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
v_v_539_ = lean_array_uget(v_bs_526_, v_i_525_);
v___x_540_ = lean_unsigned_to_nat(0u);
v_bs_x27_541_ = lean_array_uset(v_bs_526_, v_i_525_, v___x_540_);
v___x_542_ = lean_usize_to_nat(v_i_525_);
lean_inc(v_tail_513_);
lean_inc(v_v_539_);
v___x_543_ = l_Lean_mkConst(v_v_539_, v_tail_513_);
v___x_544_ = l_Lean_mkAppN(v___x_543_, v_params_514_);
lean_inc_ref(v___x_544_);
v___x_545_ = lean_infer_type(v___x_544_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
if (lean_ptr_tag(v___x_545_) == 0)
{
lean_object* v_a_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___f_550_; lean_object* v___y_551_; uint8_t v___y_552_; 
v_a_546_ = lean_ctor_get(v___x_545_, 0);
lean_inc_n(v_a_546_, 2);
lean_dec_ref_known(v___x_545_, 1);
v___x_547_ = lean_box(v___x_535_);
v___x_548_ = lean_box(v___x_532_);
v___x_549_ = lean_box(v___x_536_);
lean_inc_ref(v___x_523_);
lean_inc(v___x_522_);
lean_inc_ref(v_params_514_);
lean_inc(v___x_521_);
lean_inc(v_indName_520_);
lean_inc_ref(v_val_519_);
lean_inc_ref(v_motive_518_);
lean_inc_ref(v_ism2_517_);
lean_inc(v___x_516_);
lean_inc_ref(v_alts_515_);
v___f_550_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___boxed), 27, 20);
lean_closure_set(v___f_550_, 0, v___x_534_);
lean_closure_set(v___f_550_, 1, v_alts_515_);
lean_closure_set(v___f_550_, 2, v___x_542_);
lean_closure_set(v___f_550_, 3, v___x_547_);
lean_closure_set(v___f_550_, 4, v___x_548_);
lean_closure_set(v___f_550_, 5, v___x_549_);
lean_closure_set(v___f_550_, 6, v___x_544_);
lean_closure_set(v___f_550_, 7, v___x_516_);
lean_closure_set(v___f_550_, 8, v_ism2_517_);
lean_closure_set(v___f_550_, 9, v_motive_518_);
lean_closure_set(v___f_550_, 10, v_a_546_);
lean_closure_set(v___f_550_, 11, v_val_519_);
lean_closure_set(v___f_550_, 12, v___x_537_);
lean_closure_set(v___f_550_, 13, v_indName_520_);
lean_closure_set(v___f_550_, 14, v_v_539_);
lean_closure_set(v___f_550_, 15, v___x_521_);
lean_closure_set(v___f_550_, 16, v_params_514_);
lean_closure_set(v___f_550_, 17, v___x_522_);
lean_closure_set(v___f_550_, 18, v___x_523_);
lean_closure_set(v___f_550_, 19, v___x_538_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_546_, v___f_550_, v___x_535_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
v___y_551_ = _res.v0;
v___y_552_ = _res.v1;
}
if (v___y_552_ == 0)
{
size_t v___x_553_; size_t v___x_554_; lean_object* v___x_555_; 
v___x_553_ = ((size_t)1ULL);
v___x_554_ = lean_usize_add(v_i_525_, v___x_553_);
v___x_555_ = lean_array_uset(v_bs_x27_541_, v_i_525_, v___y_551_);
v_i_525_ = v___x_554_;
v_bs_526_ = v___x_555_;
goto _start;
}
else
{
uint8_t v_tag_558_; 
lean_dec_ref(v_bs_x27_541_);
lean_dec_ref(v___x_523_);
lean_dec(v___x_522_);
lean_dec(v___x_521_);
lean_dec(v_indName_520_);
lean_dec_ref(v_val_519_);
lean_dec_ref(v_motive_518_);
lean_dec_ref(v_ism2_517_);
lean_dec(v___x_516_);
lean_dec_ref(v_alts_515_);
lean_dec_ref(v_params_514_);
lean_dec(v_tail_513_);
v_tag_558_ = 1;
struct lean_results_1 _res = {v___y_551_, v_tag_558_};
return _res;
}
}
else
{
lean_object* v_a_559_; uint8_t v_tag_560_; 
lean_dec_ref(v___x_544_);
lean_dec(v___x_542_);
lean_dec_ref(v_bs_x27_541_);
lean_dec(v_v_539_);
lean_dec_ref(v___x_523_);
lean_dec(v___x_522_);
lean_dec(v___x_521_);
lean_dec(v_indName_520_);
lean_dec_ref(v_val_519_);
lean_dec_ref(v_motive_518_);
lean_dec_ref(v_ism2_517_);
lean_dec(v___x_516_);
lean_dec_ref(v_alts_515_);
lean_dec_ref(v_params_514_);
lean_dec(v_tail_513_);
v_a_559_ = lean_ctor_get(v___x_545_, 0);
lean_inc(v_a_559_);
lean_dec_ref_known(v___x_545_, 1);
v_tag_560_ = 1;
struct lean_results_1 _res = {v_a_559_, v_tag_560_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___boxed(lean_object** _args){
lean_object* v_tail_561_ = _args[0];
lean_object* v_params_562_ = _args[1];
lean_object* v_alts_563_ = _args[2];
lean_object* v___x_564_ = _args[3];
lean_object* v_ism2_565_ = _args[4];
lean_object* v_motive_566_ = _args[5];
lean_object* v_val_567_ = _args[6];
lean_object* v_indName_568_ = _args[7];
lean_object* v___x_569_ = _args[8];
lean_object* v___x_570_ = _args[9];
lean_object* v___x_571_ = _args[10];
lean_object* v_sz_572_ = _args[11];
lean_object* v_i_573_ = _args[12];
lean_object* v_bs_574_ = _args[13];
lean_object* v___y_575_ = _args[14];
lean_object* v___y_576_ = _args[15];
lean_object* v___y_577_ = _args[16];
lean_object* v___y_578_ = _args[17];
lean_object* v___y_579_ = _args[18];
_start:
{
size_t v_sz_boxed_580_; size_t v_i_boxed_581_; lean_object* v_res_582_; 
v_sz_boxed_580_ = lean_unbox_usize(v_sz_572_);
lean_dec(v_sz_572_);
v_i_boxed_581_ = lean_unbox_usize(v_i_573_);
lean_dec(v_i_573_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_561_, v_params_562_, v_alts_563_, v___x_564_, v_ism2_565_, v_motive_566_, v_val_567_, v_indName_568_, v___x_569_, v___x_570_, v___x_571_, v_sz_boxed_580_, v_i_boxed_581_, v_bs_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
v_res_582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_582_, 0, _res.v0);
}
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
return v_res_582_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__0(lean_object* v_motive_583_, lean_object* v___x_584_, lean_object* v_a_585_, lean_object* v_ism1_586_, uint8_t v___x_587_, uint8_t v___x_588_, uint8_t v___x_589_, lean_object* v_name_590_, lean_object* v___x_591_, lean_object* v_params_592_, lean_object* v___x_593_, lean_object* v_tail_594_, lean_object* v_alts_595_, lean_object* v_numParams_596_, lean_object* v_ism2_597_, lean_object* v_val_598_, lean_object* v_indName_599_, lean_object* v___x_600_, lean_object* v___x_601_, lean_object* v___x_602_, lean_object* v_heq_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
lean_object* v___x_609_; lean_object* v___y_610_; uint8_t v___y_611_; 
lean_inc_ref(v_motive_583_);
v___x_609_ = l_Lean_mkAppN(v_motive_583_, v___x_584_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_a_585_, v___x_609_, v___y_606_, v___y_607_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
lean_object* v___y_612_; uint8_t v___y_613_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_ism1_586_, v___y_610_, v___x_587_, v___x_588_, v___x_587_, v___x_588_, v___x_589_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v___y_612_ = _res.v0;
v___y_613_ = _res.v1;
}
if (v___y_613_ == 0)
{
lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; size_t v_sz_618_; size_t v___x_619_; lean_object* v___y_620_; uint8_t v___y_621_; 
lean_inc(v___x_591_);
v___x_614_ = l_Lean_mkConst(v_name_590_, v___x_591_);
v___x_615_ = l_Lean_mkAppN(v___x_614_, v_params_592_);
v___x_616_ = l_Lean_Expr_app___override(v___x_615_, v___y_612_);
v___x_617_ = l_Lean_mkAppN(v___x_616_, v_ism1_586_);
v_sz_618_ = lean_array_size(v___x_593_);
v___x_619_ = ((size_t)0ULL);
lean_inc_ref(v_motive_583_);
lean_inc_ref(v_ism2_597_);
lean_inc_ref(v_alts_595_);
lean_inc_ref(v_params_592_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_594_, v_params_592_, v_alts_595_, v_numParams_596_, v_ism2_597_, v_motive_583_, v_val_598_, v_indName_599_, v___x_591_, v___x_600_, v___x_601_, v_sz_618_, v___x_619_, v___x_593_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
if (v___y_621_ == 0)
{
lean_object* v___x_622_; lean_object* v___y_623_; uint8_t v___y_624_; 
v___x_622_ = l_Lean_mkAppN(v___x_617_, v___y_620_);
lean_dec(v___y_620_);
lean_inc_ref(v_heq_603_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqSymm(v_heq_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
if (v___y_624_ == 0)
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___y_634_; uint8_t v___y_635_; 
v___x_625_ = l_Lean_Expr_app___override(v___x_622_, v___y_623_);
v___x_626_ = lean_mk_empty_array_with_capacity(v___x_602_);
lean_inc_ref(v___x_626_);
v___x_627_ = lean_array_push(v___x_626_, v_motive_583_);
v___x_628_ = l_Array_append___redArg(v_params_592_, v___x_627_);
lean_dec_ref(v___x_627_);
v___x_629_ = l_Array_append___redArg(v___x_628_, v_ism1_586_);
v___x_630_ = l_Array_append___redArg(v___x_629_, v_ism2_597_);
lean_dec_ref(v_ism2_597_);
v___x_631_ = lean_array_push(v___x_626_, v_heq_603_);
v___x_632_ = l_Array_append___redArg(v___x_630_, v___x_631_);
lean_dec_ref(v___x_631_);
v___x_633_ = l_Array_append___redArg(v___x_632_, v_alts_595_);
lean_dec_ref(v_alts_595_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_633_, v___x_625_, v___x_587_, v___x_588_, v___x_587_, v___x_588_, v___x_589_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v___y_634_ = _res.v0;
v___y_635_ = _res.v1;
}
lean_dec_ref(v___x_633_);
struct lean_results_1 _res = {v___y_634_, v___y_635_};
return _res;
}
else
{
lean_dec_ref(v___x_622_);
lean_dec_ref(v_heq_603_);
lean_dec_ref(v_ism2_597_);
lean_dec_ref(v_alts_595_);
lean_dec_ref(v_params_592_);
lean_dec_ref(v_motive_583_);
struct lean_results_1 _res = {v___y_623_, v___y_624_};
return _res;
}
}
else
{
uint8_t v_tag_636_; 
lean_dec_ref(v___x_617_);
lean_dec_ref(v_heq_603_);
lean_dec_ref(v_ism2_597_);
lean_dec_ref(v_alts_595_);
lean_dec_ref(v_params_592_);
lean_dec_ref(v_motive_583_);
v_tag_636_ = 1;
struct lean_results_1 _res = {v___y_620_, v_tag_636_};
return _res;
}
}
else
{
lean_dec_ref(v_heq_603_);
lean_dec_ref(v___x_601_);
lean_dec(v___x_600_);
lean_dec(v_indName_599_);
lean_dec_ref(v_val_598_);
lean_dec_ref(v_ism2_597_);
lean_dec(v_numParams_596_);
lean_dec_ref(v_alts_595_);
lean_dec(v_tail_594_);
lean_dec_ref(v___x_593_);
lean_dec_ref(v_params_592_);
lean_dec(v___x_591_);
lean_dec(v_name_590_);
lean_dec_ref(v_motive_583_);
struct lean_results_1 _res = {v___y_612_, v___y_613_};
return _res;
}
}
else
{
lean_dec_ref(v_heq_603_);
lean_dec_ref(v___x_601_);
lean_dec(v___x_600_);
lean_dec(v_indName_599_);
lean_dec_ref(v_val_598_);
lean_dec_ref(v_ism2_597_);
lean_dec(v_numParams_596_);
lean_dec_ref(v_alts_595_);
lean_dec(v_tail_594_);
lean_dec_ref(v___x_593_);
lean_dec_ref(v_params_592_);
lean_dec(v___x_591_);
lean_dec(v_name_590_);
lean_dec_ref(v_motive_583_);
struct lean_results_1 _res = {v___y_610_, v___y_611_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0___boxed(lean_object** _args){
lean_object* v_motive_637_ = _args[0];
lean_object* v___x_638_ = _args[1];
lean_object* v_a_639_ = _args[2];
lean_object* v_ism1_640_ = _args[3];
lean_object* v___x_641_ = _args[4];
lean_object* v___x_642_ = _args[5];
lean_object* v___x_643_ = _args[6];
lean_object* v_name_644_ = _args[7];
lean_object* v___x_645_ = _args[8];
lean_object* v_params_646_ = _args[9];
lean_object* v___x_647_ = _args[10];
lean_object* v_tail_648_ = _args[11];
lean_object* v_alts_649_ = _args[12];
lean_object* v_numParams_650_ = _args[13];
lean_object* v_ism2_651_ = _args[14];
lean_object* v_val_652_ = _args[15];
lean_object* v_indName_653_ = _args[16];
lean_object* v___x_654_ = _args[17];
lean_object* v___x_655_ = _args[18];
lean_object* v___x_656_ = _args[19];
lean_object* v_heq_657_ = _args[20];
lean_object* v___y_658_ = _args[21];
lean_object* v___y_659_ = _args[22];
lean_object* v___y_660_ = _args[23];
lean_object* v___y_661_ = _args[24];
lean_object* v___y_662_ = _args[25];
_start:
{
uint8_t v___x_20659__boxed_663_; uint8_t v___x_20660__boxed_664_; uint8_t v___x_20661__boxed_665_; lean_object* v_res_666_; 
v___x_20659__boxed_663_ = lean_unbox(v___x_641_);
v___x_20660__boxed_664_ = lean_unbox(v___x_642_);
v___x_20661__boxed_665_ = lean_unbox(v___x_643_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet___lam__0(v_motive_637_, v___x_638_, v_a_639_, v_ism1_640_, v___x_20659__boxed_663_, v___x_20660__boxed_664_, v___x_20661__boxed_665_, v_name_644_, v___x_645_, v_params_646_, v___x_647_, v_tail_648_, v_alts_649_, v_numParams_650_, v_ism2_651_, v_val_652_, v_indName_653_, v___x_654_, v___x_655_, v___x_656_, v_heq_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_);
v_res_666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_666_, 0, _res.v0);
}
lean_dec(v___y_661_);
lean_dec_ref(v___y_660_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___x_656_);
lean_dec_ref(v_ism1_640_);
lean_dec_ref(v___x_638_);
return v_res_666_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__1(lean_object* v_indName_667_, lean_object* v_tail_668_, lean_object* v_params_669_, lean_object* v_ism1_670_, lean_object* v_ism2_671_, lean_object* v_motive_672_, lean_object* v___x_673_, uint8_t v___x_674_, uint8_t v___x_675_, uint8_t v___x_676_, lean_object* v_name_677_, lean_object* v___x_678_, lean_object* v___x_679_, lean_object* v_numParams_680_, lean_object* v_val_681_, lean_object* v___x_682_, lean_object* v___x_683_, lean_object* v_alts_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___y_696_; uint8_t v___y_697_; 
lean_inc(v_indName_667_);
v___x_690_ = l_Lean_mkCtorIdxName(v_indName_667_);
lean_inc(v_tail_668_);
v___x_691_ = l_Lean_mkConst(v___x_690_, v_tail_668_);
lean_inc_ref_n(v_params_669_, 2);
v___x_692_ = l_Array_append___redArg(v_params_669_, v_ism1_670_);
lean_inc_ref(v___x_691_);
v___x_693_ = l_Lean_mkAppN(v___x_691_, v___x_692_);
lean_dec_ref(v___x_692_);
v___x_694_ = l_Array_append___redArg(v_params_669_, v_ism2_671_);
v___x_695_ = l_Lean_mkAppN(v___x_691_, v___x_694_);
lean_dec_ref(v___x_694_);
lean_inc_ref(v___x_695_);
lean_inc_ref(v___x_693_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_693_, v___x_695_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
v___y_696_ = _res.v0;
v___y_697_ = _res.v1;
}
if (v___y_697_ == 0)
{
lean_object* v___y_698_; uint8_t v___y_699_; 
lean_inc_ref(v___x_695_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_695_, v___x_693_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
v___y_698_ = _res.v0;
v___y_699_ = _res.v1;
}
if (v___y_699_ == 0)
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___f_703_; lean_object* v___x_704_; 
v___x_700_ = lean_box(v___x_674_);
v___x_701_ = lean_box(v___x_675_);
v___x_702_ = lean_box(v___x_676_);
v___f_703_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__0___boxed), 26, 20);
lean_closure_set(v___f_703_, 0, v_motive_672_);
lean_closure_set(v___f_703_, 1, v___x_673_);
lean_closure_set(v___f_703_, 2, v___y_698_);
lean_closure_set(v___f_703_, 3, v_ism1_670_);
lean_closure_set(v___f_703_, 4, v___x_700_);
lean_closure_set(v___f_703_, 5, v___x_701_);
lean_closure_set(v___f_703_, 6, v___x_702_);
lean_closure_set(v___f_703_, 7, v_name_677_);
lean_closure_set(v___f_703_, 8, v___x_678_);
lean_closure_set(v___f_703_, 9, v_params_669_);
lean_closure_set(v___f_703_, 10, v___x_679_);
lean_closure_set(v___f_703_, 11, v_tail_668_);
lean_closure_set(v___f_703_, 12, v_alts_684_);
lean_closure_set(v___f_703_, 13, v_numParams_680_);
lean_closure_set(v___f_703_, 14, v_ism2_671_);
lean_closure_set(v___f_703_, 15, v_val_681_);
lean_closure_set(v___f_703_, 16, v_indName_667_);
lean_closure_set(v___f_703_, 17, v___x_682_);
lean_closure_set(v___f_703_, 18, v___x_695_);
lean_closure_set(v___f_703_, 19, v___x_683_);
v___x_704_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_704_, v___y_696_, v___f_703_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
}
else
{
lean_dec(v___y_696_);
lean_dec_ref(v___x_695_);
lean_dec_ref(v_alts_684_);
lean_dec(v___x_683_);
lean_dec(v___x_682_);
lean_dec_ref(v_val_681_);
lean_dec(v_numParams_680_);
lean_dec_ref(v___x_679_);
lean_dec(v___x_678_);
lean_dec(v_name_677_);
lean_dec_ref(v___x_673_);
lean_dec_ref(v_motive_672_);
lean_dec_ref(v_ism2_671_);
lean_dec_ref(v_ism1_670_);
lean_dec_ref(v_params_669_);
lean_dec(v_tail_668_);
lean_dec(v_indName_667_);
struct lean_results_1 _res = {v___y_698_, v___y_699_};
return _res;
}
}
else
{
lean_dec_ref(v___x_695_);
lean_dec_ref(v___x_693_);
lean_dec_ref(v_alts_684_);
lean_dec(v___x_683_);
lean_dec(v___x_682_);
lean_dec_ref(v_val_681_);
lean_dec(v_numParams_680_);
lean_dec_ref(v___x_679_);
lean_dec(v___x_678_);
lean_dec(v_name_677_);
lean_dec_ref(v___x_673_);
lean_dec_ref(v_motive_672_);
lean_dec_ref(v_ism2_671_);
lean_dec_ref(v_ism1_670_);
lean_dec_ref(v_params_669_);
lean_dec(v_tail_668_);
lean_dec(v_indName_667_);
struct lean_results_1 _res = {v___y_696_, v___y_697_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1___boxed(lean_object** _args){
lean_object* v_indName_707_ = _args[0];
lean_object* v_tail_708_ = _args[1];
lean_object* v_params_709_ = _args[2];
lean_object* v_ism1_710_ = _args[3];
lean_object* v_ism2_711_ = _args[4];
lean_object* v_motive_712_ = _args[5];
lean_object* v___x_713_ = _args[6];
lean_object* v___x_714_ = _args[7];
lean_object* v___x_715_ = _args[8];
lean_object* v___x_716_ = _args[9];
lean_object* v_name_717_ = _args[10];
lean_object* v___x_718_ = _args[11];
lean_object* v___x_719_ = _args[12];
lean_object* v_numParams_720_ = _args[13];
lean_object* v_val_721_ = _args[14];
lean_object* v___x_722_ = _args[15];
lean_object* v___x_723_ = _args[16];
lean_object* v_alts_724_ = _args[17];
lean_object* v___y_725_ = _args[18];
lean_object* v___y_726_ = _args[19];
lean_object* v___y_727_ = _args[20];
lean_object* v___y_728_ = _args[21];
lean_object* v___y_729_ = _args[22];
_start:
{
uint8_t v___x_20773__boxed_730_; uint8_t v___x_20774__boxed_731_; uint8_t v___x_20775__boxed_732_; lean_object* v_res_733_; 
v___x_20773__boxed_730_ = lean_unbox(v___x_714_);
v___x_20774__boxed_731_ = lean_unbox(v___x_715_);
v___x_20775__boxed_732_ = lean_unbox(v___x_716_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet___lam__1(v_indName_707_, v_tail_708_, v_params_709_, v_ism1_710_, v_ism2_711_, v_motive_712_, v___x_713_, v___x_20773__boxed_730_, v___x_20774__boxed_731_, v___x_20775__boxed_732_, v_name_717_, v___x_718_, v___x_719_, v_numParams_720_, v_val_721_, v___x_722_, v___x_723_, v_alts_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v_res_733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_733_, 0, _res.v0);
}
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
return v_res_733_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0(lean_object* v_snd_734_, lean_object* v_x_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
uint8_t v_tag_741_; 
v_tag_741_ = 0;
struct lean_results_1 _res = {v_snd_734_, v_tag_741_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0___boxed(lean_object* v_snd_742_, lean_object* v_x_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v_res_749_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0(v_snd_742_, v_x_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec_ref(v_x_743_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(size_t v_sz_750_, size_t v_i_751_, lean_object* v_bs_752_){
_start:
{
uint8_t v___x_753_; 
v___x_753_ = lean_usize_dec_lt(v_i_751_, v_sz_750_);
if (v___x_753_ == 0)
{
return v_bs_752_;
}
else
{
lean_object* v_v_754_; lean_object* v_fst_755_; lean_object* v_snd_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_770_; 
v_v_754_ = lean_array_uget(v_bs_752_, v_i_751_);
v_fst_755_ = lean_ctor_get(v_v_754_, 0);
v_snd_756_ = lean_ctor_get(v_v_754_, 1);
v_isSharedCheck_770_ = !lean_is_exclusive(v_v_754_);
if (v_isSharedCheck_770_ == 0)
{
v___x_758_ = v_v_754_;
v_isShared_759_ = v_isSharedCheck_770_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_snd_756_);
lean_inc(v_fst_755_);
lean_dec(v_v_754_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_770_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
lean_object* v___x_760_; lean_object* v_bs_x27_761_; lean_object* v___f_762_; lean_object* v___x_764_; 
v___x_760_ = lean_unsigned_to_nat(0u);
v_bs_x27_761_ = lean_array_uset(v_bs_752_, v_i_751_, v___x_760_);
v___f_762_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0___boxed), 7, 1);
lean_closure_set(v___f_762_, 0, v_snd_756_);
if (v_isShared_759_ == 0)
{
lean_ctor_set(v___x_758_, 1, v___f_762_);
v___x_764_ = v___x_758_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_fst_755_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v___f_762_);
v___x_764_ = v_reuseFailAlloc_769_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
size_t v___x_765_; size_t v___x_766_; lean_object* v___x_767_; 
v___x_765_ = ((size_t)1ULL);
v___x_766_ = lean_usize_add(v_i_751_, v___x_765_);
v___x_767_ = lean_array_uset(v_bs_x27_761_, v_i_751_, v___x_764_);
v_i_751_ = v___x_766_;
v_bs_752_ = v___x_767_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___boxed(lean_object* v_sz_771_, lean_object* v_i_772_, lean_object* v_bs_773_){
_start:
{
size_t v_sz_boxed_774_; size_t v_i_boxed_775_; lean_object* v_res_776_; 
v_sz_boxed_774_ = lean_unbox_usize(v_sz_771_);
lean_dec(v_sz_771_);
v_i_boxed_775_ = lean_unbox_usize(v_i_772_);
lean_dec(v_i_772_);
v_res_776_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_boxed_774_, v_i_boxed_775_, v_bs_773_);
return v_res_776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0(lean_object* v___x_777_, lean_object* v___x_778_, lean_object* v_a_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_){
_start:
{
lean_object* v___x_19913__overap_785_; lean_object* v___x_786_; 
v___x_19913__overap_785_ = l_instInhabitedOfMonad___redArg(v___x_777_, v___x_778_);
lean_inc(v___y_783_);
lean_inc_ref(v___y_782_);
lean_inc(v___y_781_);
lean_inc_ref(v___y_780_);
v___x_786_ = lean_apply_5(v___x_19913__overap_785_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, lean_box(0));
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed(lean_object* v___x_787_, lean_object* v___x_788_, lean_object* v_a_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
v_res_795_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0(v___x_787_, v___x_788_, v_a_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec_ref(v_a_789_);
return v_res_795_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0(void){
_start:
{
lean_object* v___x_796_; 
v___x_796_ = l_instMonadEIO___redArg();
return v___x_796_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1(void){
_start:
{
lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_797_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0);
v___x_798_ = l_StateRefT_x27_instMonad___redArg(v___x_797_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1___boxed(lean_object* v_acc_803_, lean_object* v_declInfos_804_, lean_object* v_k_805_, lean_object* v_kind_806_, lean_object* v_x_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_){
_start:
{
uint8_t v_kind_boxed_813_; lean_object* v_res_814_; 
v_kind_boxed_813_ = lean_unbox(v_kind_806_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1(v_acc_803_, v_declInfos_804_, v_k_805_, v_kind_boxed_813_, v_x_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
return v_res_814_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(lean_object* v_declInfos_815_, lean_object* v_k_816_, uint8_t v_kind_817_, lean_object* v_acc_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
lean_object* v___x_824_; lean_object* v_toApplicative_825_; lean_object* v_toFunctor_826_; lean_object* v_toSeq_827_; lean_object* v_toSeqLeft_828_; lean_object* v_toSeqRight_829_; lean_object* v___f_830_; lean_object* v___f_831_; lean_object* v___f_832_; lean_object* v___f_833_; lean_object* v___x_834_; lean_object* v___f_835_; lean_object* v___f_836_; lean_object* v___f_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v_toApplicative_841_; lean_object* v___x_843_; uint8_t v_isShared_844_; uint8_t v_isSharedCheck_892_; 
v___x_824_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1);
v_toApplicative_825_ = lean_ctor_get(v___x_824_, 0);
v_toFunctor_826_ = lean_ctor_get(v_toApplicative_825_, 0);
v_toSeq_827_ = lean_ctor_get(v_toApplicative_825_, 2);
v_toSeqLeft_828_ = lean_ctor_get(v_toApplicative_825_, 3);
v_toSeqRight_829_ = lean_ctor_get(v_toApplicative_825_, 4);
v___f_830_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2));
v___f_831_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3));
lean_inc_ref_n(v_toFunctor_826_, 2);
v___f_832_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_832_, 0, v_toFunctor_826_);
v___f_833_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_833_, 0, v_toFunctor_826_);
v___x_834_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_834_, 0, v___f_832_);
lean_ctor_set(v___x_834_, 1, v___f_833_);
lean_inc(v_toSeqRight_829_);
v___f_835_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_835_, 0, v_toSeqRight_829_);
lean_inc(v_toSeqLeft_828_);
v___f_836_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_836_, 0, v_toSeqLeft_828_);
lean_inc(v_toSeq_827_);
v___f_837_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_837_, 0, v_toSeq_827_);
v___x_838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_838_, 0, v___x_834_);
lean_ctor_set(v___x_838_, 1, v___f_830_);
lean_ctor_set(v___x_838_, 2, v___f_837_);
lean_ctor_set(v___x_838_, 3, v___f_836_);
lean_ctor_set(v___x_838_, 4, v___f_835_);
v___x_839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
lean_ctor_set(v___x_839_, 1, v___f_831_);
v___x_840_ = l_StateRefT_x27_instMonad___redArg(v___x_839_);
v_toApplicative_841_ = lean_ctor_get(v___x_840_, 0);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_892_ == 0)
{
lean_object* v_unused_893_; 
v_unused_893_ = lean_ctor_get(v___x_840_, 1);
lean_dec(v_unused_893_);
v___x_843_ = v___x_840_;
v_isShared_844_ = v_isSharedCheck_892_;
goto v_resetjp_842_;
}
else
{
lean_inc(v_toApplicative_841_);
lean_dec(v___x_840_);
v___x_843_ = lean_box(0);
v_isShared_844_ = v_isSharedCheck_892_;
goto v_resetjp_842_;
}
v_resetjp_842_:
{
lean_object* v_toFunctor_845_; lean_object* v_toSeq_846_; lean_object* v_toSeqLeft_847_; lean_object* v_toSeqRight_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_890_; 
v_toFunctor_845_ = lean_ctor_get(v_toApplicative_841_, 0);
v_toSeq_846_ = lean_ctor_get(v_toApplicative_841_, 2);
v_toSeqLeft_847_ = lean_ctor_get(v_toApplicative_841_, 3);
v_toSeqRight_848_ = lean_ctor_get(v_toApplicative_841_, 4);
v_isSharedCheck_890_ = !lean_is_exclusive(v_toApplicative_841_);
if (v_isSharedCheck_890_ == 0)
{
lean_object* v_unused_891_; 
v_unused_891_ = lean_ctor_get(v_toApplicative_841_, 1);
lean_dec(v_unused_891_);
v___x_850_ = v_toApplicative_841_;
v_isShared_851_ = v_isSharedCheck_890_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_toSeqRight_848_);
lean_inc(v_toSeqLeft_847_);
lean_inc(v_toSeq_846_);
lean_inc(v_toFunctor_845_);
lean_dec(v_toApplicative_841_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_890_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___f_852_; lean_object* v___f_853_; lean_object* v___f_854_; lean_object* v___f_855_; lean_object* v___x_856_; lean_object* v___f_857_; lean_object* v___f_858_; lean_object* v___f_859_; lean_object* v___x_861_; 
v___f_852_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4));
v___f_853_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5));
lean_inc_ref(v_toFunctor_845_);
v___f_854_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_854_, 0, v_toFunctor_845_);
v___f_855_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_855_, 0, v_toFunctor_845_);
v___x_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_856_, 0, v___f_854_);
lean_ctor_set(v___x_856_, 1, v___f_855_);
v___f_857_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_857_, 0, v_toSeqRight_848_);
v___f_858_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_858_, 0, v_toSeqLeft_847_);
v___f_859_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_859_, 0, v_toSeq_846_);
if (v_isShared_851_ == 0)
{
lean_ctor_set(v___x_850_, 4, v___f_857_);
lean_ctor_set(v___x_850_, 3, v___f_858_);
lean_ctor_set(v___x_850_, 2, v___f_859_);
lean_ctor_set(v___x_850_, 1, v___f_852_);
lean_ctor_set(v___x_850_, 0, v___x_856_);
v___x_861_ = v___x_850_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v___x_856_);
lean_ctor_set(v_reuseFailAlloc_889_, 1, v___f_852_);
lean_ctor_set(v_reuseFailAlloc_889_, 2, v___f_859_);
lean_ctor_set(v_reuseFailAlloc_889_, 3, v___f_858_);
lean_ctor_set(v_reuseFailAlloc_889_, 4, v___f_857_);
v___x_861_ = v_reuseFailAlloc_889_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
lean_object* v___x_863_; 
if (v_isShared_844_ == 0)
{
lean_ctor_set(v___x_843_, 1, v___f_853_);
lean_ctor_set(v___x_843_, 0, v___x_861_);
v___x_863_ = v___x_843_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_861_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v___f_853_);
v___x_863_ = v_reuseFailAlloc_888_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
lean_object* v___x_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_864_ = lean_array_get_size(v_acc_818_);
v___x_865_ = lean_array_get_size(v_declInfos_815_);
v___x_866_ = lean_nat_dec_lt(v___x_864_, v___x_865_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; 
lean_dec_ref(v___x_863_);
lean_dec_ref(v_declInfos_815_);
lean_inc(v___y_822_);
lean_inc_ref(v___y_821_);
lean_inc(v___y_820_);
lean_inc_ref(v___y_819_);
v___x_867_ = lean_apply_6(v_k_816_, v_acc_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_867_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_867_);
lean_dec_ref(v___x_867_);
return _res;
}
else
{
lean_object* v___x_868_; uint8_t v___x_869_; lean_object* v___x_870_; lean_object* v___f_871_; lean_object* v___f_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v_snd_877_; lean_object* v_fst_878_; lean_object* v_fst_879_; lean_object* v_snd_880_; lean_object* v___x_881_; lean_object* v___f_882_; lean_object* v___x_883_; 
v___x_868_ = lean_box(0);
v___x_869_ = 0;
v___x_870_ = l_Lean_instInhabitedExpr;
v___f_871_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed), 8, 2);
lean_closure_set(v___f_871_, 0, v___x_863_);
lean_closure_set(v___f_871_, 1, v___x_870_);
v___f_872_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_872_, 0, v___f_871_);
v___x_873_ = lean_box(v___x_869_);
v___x_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_874_, 0, v___x_873_);
lean_ctor_set(v___x_874_, 1, v___f_872_);
v___x_875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_875_, 0, v___x_868_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
v___x_876_ = lean_array_get(v___x_875_, v_declInfos_815_, v___x_864_);
lean_dec_ref_known(v___x_875_, 2);
v_snd_877_ = lean_ctor_get(v___x_876_, 1);
lean_inc(v_snd_877_);
v_fst_878_ = lean_ctor_get(v___x_876_, 0);
lean_inc(v_fst_878_);
lean_dec(v___x_876_);
v_fst_879_ = lean_ctor_get(v_snd_877_, 0);
lean_inc(v_fst_879_);
v_snd_880_ = lean_ctor_get(v_snd_877_, 1);
lean_inc(v_snd_880_);
lean_dec(v_snd_877_);
v___x_881_ = lean_box(v_kind_817_);
lean_inc_ref(v_acc_818_);
v___f_882_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1___boxed), 10, 4);
lean_closure_set(v___f_882_, 0, v_acc_818_);
lean_closure_set(v___f_882_, 1, v_declInfos_815_);
lean_closure_set(v___f_882_, 2, v_k_816_);
lean_closure_set(v___f_882_, 3, v___x_881_);
lean_inc(v___y_822_);
lean_inc_ref(v___y_821_);
lean_inc(v___y_820_);
lean_inc_ref(v___y_819_);
v___x_883_ = lean_apply_6(v_snd_880_, v_acc_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, lean_box(0));
if (lean_ptr_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; uint8_t v___x_885_; 
v_a_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_a_884_);
lean_dec_ref_known(v___x_883_, 1);
v___x_885_ = lean_unbox(v_fst_879_);
lean_dec(v_fst_879_);
return l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_fst_878_, v___x_885_, v_a_884_, v___f_882_, v_kind_817_, v___y_819_, v___y_820_, v___y_821_, v___y_822_);
}
else
{
lean_dec_ref(v___f_882_);
lean_dec(v_fst_879_);
lean_dec(v_fst_878_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_883_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_883_);
lean_dec_ref(v___x_883_);
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1(lean_object* v_acc_894_, lean_object* v_declInfos_895_, lean_object* v_k_896_, uint8_t v_kind_897_, lean_object* v_x_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_){
_start:
{
lean_object* v___x_904_; 
v___x_904_ = lean_array_push(v_acc_894_, v_x_898_);
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_895_, v_k_896_, v_kind_897_, v___x_904_, v___y_899_, v___y_900_, v___y_901_, v___y_902_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___boxed(lean_object* v_declInfos_907_, lean_object* v_k_908_, lean_object* v_kind_909_, lean_object* v_acc_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
uint8_t v_kind_boxed_916_; lean_object* v_res_917_; 
v_kind_boxed_916_ = lean_unbox(v_kind_909_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_907_, v_k_908_, v_kind_boxed_916_, v_acc_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
v_res_917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_917_, 0, _res.v0);
}
lean_dec(v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec(v___y_912_);
lean_dec_ref(v___y_911_);
return v_res_917_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(lean_object* v_declInfos_918_, lean_object* v_k_919_, uint8_t v_kind_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v___x_926_; 
v___x_926_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_918_, v_k_919_, v_kind_920_, v___x_926_, v___y_921_, v___y_922_, v___y_923_, v___y_924_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___boxed(lean_object* v_declInfos_929_, lean_object* v_k_930_, lean_object* v_kind_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
uint8_t v_kind_boxed_937_; lean_object* v_res_938_; 
v_kind_boxed_937_ = lean_unbox(v_kind_931_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(v_declInfos_929_, v_k_930_, v_kind_boxed_937_, v___y_932_, v___y_933_, v___y_934_, v___y_935_);
v_res_938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_938_, 0, _res.v0);
}
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec(v___y_933_);
lean_dec_ref(v___y_932_);
return v_res_938_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(size_t v_sz_939_, size_t v_i_940_, lean_object* v_bs_941_){
_start:
{
uint8_t v___x_942_; 
v___x_942_ = lean_usize_dec_lt(v_i_940_, v_sz_939_);
if (v___x_942_ == 0)
{
return v_bs_941_;
}
else
{
lean_object* v_v_943_; lean_object* v_fst_944_; lean_object* v_snd_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_961_; 
v_v_943_ = lean_array_uget(v_bs_941_, v_i_940_);
v_fst_944_ = lean_ctor_get(v_v_943_, 0);
v_snd_945_ = lean_ctor_get(v_v_943_, 1);
v_isSharedCheck_961_ = !lean_is_exclusive(v_v_943_);
if (v_isSharedCheck_961_ == 0)
{
v___x_947_ = v_v_943_;
v_isShared_948_ = v_isSharedCheck_961_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_snd_945_);
lean_inc(v_fst_944_);
lean_dec(v_v_943_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_961_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_949_; lean_object* v_bs_x27_950_; uint8_t v___x_951_; lean_object* v___x_952_; lean_object* v___x_954_; 
v___x_949_ = lean_unsigned_to_nat(0u);
v_bs_x27_950_ = lean_array_uset(v_bs_941_, v_i_940_, v___x_949_);
v___x_951_ = 0;
v___x_952_ = lean_box(v___x_951_);
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 0, v___x_952_);
v___x_954_ = v___x_947_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v___x_952_);
lean_ctor_set(v_reuseFailAlloc_960_, 1, v_snd_945_);
v___x_954_ = v_reuseFailAlloc_960_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
lean_object* v___x_955_; size_t v___x_956_; size_t v___x_957_; lean_object* v___x_958_; 
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v_fst_944_);
lean_ctor_set(v___x_955_, 1, v___x_954_);
v___x_956_ = ((size_t)1ULL);
v___x_957_ = lean_usize_add(v_i_940_, v___x_956_);
v___x_958_ = lean_array_uset(v_bs_x27_950_, v_i_940_, v___x_955_);
v_i_940_ = v___x_957_;
v_bs_941_ = v___x_958_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16___boxed(lean_object* v_sz_962_, lean_object* v_i_963_, lean_object* v_bs_964_){
_start:
{
size_t v_sz_boxed_965_; size_t v_i_boxed_966_; lean_object* v_res_967_; 
v_sz_boxed_965_ = lean_unbox_usize(v_sz_962_);
lean_dec(v_sz_962_);
v_i_boxed_966_ = lean_unbox_usize(v_i_963_);
lean_dec(v_i_963_);
v_res_967_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_boxed_965_, v_i_boxed_966_, v_bs_964_);
return v_res_967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(lean_object* v_declInfos_968_, lean_object* v_k_969_, uint8_t v_kind_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
size_t v_sz_976_; size_t v___x_977_; lean_object* v___x_978_; 
v_sz_976_ = lean_array_size(v_declInfos_968_);
v___x_977_ = ((size_t)0ULL);
v___x_978_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_976_, v___x_977_, v_declInfos_968_);
return l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(v___x_978_, v_k_969_, v_kind_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9___boxed(lean_object* v_declInfos_981_, lean_object* v_k_982_, lean_object* v_kind_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
uint8_t v_kind_boxed_989_; lean_object* v_res_990_; 
v_kind_boxed_989_ = lean_unbox(v_kind_983_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(v_declInfos_981_, v_k_982_, v_kind_boxed_989_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
v_res_990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_990_, 0, _res.v0);
}
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
lean_dec(v___y_985_);
lean_dec_ref(v___y_984_);
return v_res_990_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(lean_object* v_declInfos_991_, lean_object* v_k_992_, uint8_t v_kind_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_){
_start:
{
size_t v_sz_999_; size_t v___x_1000_; lean_object* v___x_1001_; 
v_sz_999_ = lean_array_size(v_declInfos_991_);
v___x_1000_ = ((size_t)0ULL);
v___x_1001_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_999_, v___x_1000_, v_declInfos_991_);
return l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(v___x_1001_, v_k_992_, v_kind_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7___boxed(lean_object* v_declInfos_1004_, lean_object* v_k_1005_, lean_object* v_kind_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
uint8_t v_kind_boxed_1012_; lean_object* v_res_1013_; 
v_kind_boxed_1012_ = lean_unbox(v_kind_1006_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(v_declInfos_1004_, v_k_1005_, v_kind_boxed_1012_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
v_res_1013_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1013_, 0, _res.v0);
}
lean_dec(v___y_1010_);
lean_dec_ref(v___y_1009_);
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
return v_res_1013_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(lean_object* v___x_1015_, lean_object* v___x_1016_, lean_object* v___x_1017_, lean_object* v_motive_1018_, lean_object* v_zs1_1019_, uint8_t v___x_1020_, uint8_t v___x_1021_, uint8_t v___x_1022_, lean_object* v_v_1023_, lean_object* v___x_1024_, lean_object* v___x_1025_, lean_object* v_zs2_1026_, lean_object* v_ctorRet2_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1038_ = l_Lean_mkAppN(v___x_1015_, v_zs2_1026_);
v___x_1039_ = lean_whnf(v_ctorRet2_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_);
if (lean_ptr_tag(v___x_1039_) == 0)
{
lean_object* v_a_1040_; lean_object* v___y_1042_; uint8_t v___x_1062_; 
v_a_1040_ = lean_ctor_get(v___x_1039_, 0);
lean_inc(v_a_1040_);
lean_dec_ref_known(v___x_1039_, 1);
v___x_1062_ = l_Lean_Expr_isApp(v_a_1040_);
if (v___x_1062_ == 0)
{
lean_object* v___x_1063_; 
lean_dec(v_a_1040_);
v___x_1063_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
v___y_1042_ = v___x_1063_;
goto v___jp_1041_;
}
else
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1064_ = l_Lean_Expr_getAppNumArgs(v_a_1040_);
v___x_1065_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1064_, v_a_1040_);
lean_dec(v_a_1040_);
lean_dec(v___x_1064_);
v___y_1042_ = v___x_1065_;
goto v___jp_1041_;
}
v___jp_1041_:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___y_1050_; uint8_t v___y_1051_; 
v___x_1043_ = lean_array_get_size(v___y_1042_);
v___x_1044_ = l_Array_toSubarray___redArg(v___y_1042_, v___x_1016_, v___x_1043_);
v___x_1045_ = l_Subarray_copy___redArg(v___x_1044_);
v___x_1046_ = lean_array_push(v___x_1045_, v___x_1038_);
v___x_1047_ = l_Array_append___redArg(v___x_1017_, v___x_1046_);
lean_dec_ref(v___x_1046_);
v___x_1048_ = l_Lean_mkAppN(v_motive_1018_, v___x_1047_);
lean_dec_ref(v___x_1047_);
v___x_1049_ = l_Array_append___redArg(v_zs1_1019_, v_zs2_1026_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1049_, v___x_1048_, v___x_1020_, v___x_1021_, v___x_1021_, v___x_1022_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_);
v___y_1050_ = _res.v0;
v___y_1051_ = _res.v1;
}
lean_dec_ref(v___x_1049_);
if (v___y_1051_ == 0)
{
if (lean_obj_tag(v_v_1023_) == 1)
{
lean_object* v_str_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
v_str_1052_ = lean_ctor_get(v_v_1023_, 1);
lean_inc_ref(v_str_1052_);
lean_dec_ref_known(v_v_1023_, 2);
v___x_1053_ = lean_box(0);
v___x_1054_ = l_Lean_Name_str___override(v___x_1053_, v_str_1052_);
v___y_1034_ = v___y_1050_;
v___y_1035_ = v___x_1054_;
goto v___jp_1033_;
}
else
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; 
lean_dec(v_v_1023_);
v___x_1055_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0));
v___x_1056_ = lean_nat_add(v___x_1024_, v___x_1025_);
v___x_1057_ = l_Nat_reprFast(v___x_1056_);
lean_dec(v___x_1056_);
v___x_1058_ = lean_string_append(v___x_1055_, v___x_1057_);
lean_dec_ref(v___x_1057_);
v___x_1059_ = lean_box(0);
v___x_1060_ = l_Lean_Name_str___override(v___x_1059_, v___x_1058_);
v___y_1034_ = v___y_1050_;
v___y_1035_ = v___x_1060_;
goto v___jp_1033_;
}
}
else
{
uint8_t v_tag_1061_; 
lean_dec(v_v_1023_);
v_tag_1061_ = 1;
struct lean_results_1 _res = {v___y_1050_, v_tag_1061_};
return _res;
}
}
}
else
{
lean_object* v_a_1066_; uint8_t v_tag_1067_; 
lean_dec_ref(v___x_1038_);
lean_dec(v_v_1023_);
lean_dec_ref(v_zs1_1019_);
lean_dec_ref(v_motive_1018_);
lean_dec_ref(v___x_1017_);
lean_dec(v___x_1016_);
v_a_1066_ = lean_ctor_get(v___x_1039_, 0);
lean_inc(v_a_1066_);
lean_dec_ref_known(v___x_1039_, 1);
v_tag_1067_ = 1;
struct lean_results_1 _res = {v_a_1066_, v_tag_1067_};
return _res;
}
v___jp_1033_:
{
lean_object* v___x_1036_; uint8_t v_tag_1037_; 
v___x_1036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1036_, 0, v___y_1035_);
lean_ctor_set(v___x_1036_, 1, v___y_1034_);
v_tag_1037_ = 0;
struct lean_results_1 _res = {v___x_1036_, v_tag_1037_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_1068_ = _args[0];
lean_object* v___x_1069_ = _args[1];
lean_object* v___x_1070_ = _args[2];
lean_object* v_motive_1071_ = _args[3];
lean_object* v_zs1_1072_ = _args[4];
lean_object* v___x_1073_ = _args[5];
lean_object* v___x_1074_ = _args[6];
lean_object* v___x_1075_ = _args[7];
lean_object* v_v_1076_ = _args[8];
lean_object* v___x_1077_ = _args[9];
lean_object* v___x_1078_ = _args[10];
lean_object* v_zs2_1079_ = _args[11];
lean_object* v_ctorRet2_1080_ = _args[12];
lean_object* v___y_1081_ = _args[13];
lean_object* v___y_1082_ = _args[14];
lean_object* v___y_1083_ = _args[15];
lean_object* v___y_1084_ = _args[16];
lean_object* v___y_1085_ = _args[17];
_start:
{
uint8_t v___x_21236__boxed_1086_; uint8_t v___x_21237__boxed_1087_; uint8_t v___x_21238__boxed_1088_; lean_object* v_res_1089_; 
v___x_21236__boxed_1086_ = lean_unbox(v___x_1073_);
v___x_21237__boxed_1087_ = lean_unbox(v___x_1074_);
v___x_21238__boxed_1088_ = lean_unbox(v___x_1075_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(v___x_1068_, v___x_1069_, v___x_1070_, v_motive_1071_, v_zs1_1072_, v___x_21236__boxed_1086_, v___x_21237__boxed_1087_, v___x_21238__boxed_1088_, v_v_1076_, v___x_1077_, v___x_1078_, v_zs2_1079_, v_ctorRet2_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v_res_1089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1089_, 0, _res.v0);
}
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec_ref(v_zs2_1079_);
lean_dec(v___x_1078_);
lean_dec(v___x_1077_);
return v_res_1089_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(lean_object* v___x_1090_, lean_object* v___x_1091_, lean_object* v_motive_1092_, uint8_t v___x_1093_, uint8_t v___x_1094_, uint8_t v___x_1095_, lean_object* v_v_1096_, lean_object* v___x_1097_, lean_object* v___x_1098_, lean_object* v_a_1099_, lean_object* v_zs1_1100_, lean_object* v_ctorRet1_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; 
lean_inc_ref(v___x_1090_);
v___x_1107_ = l_Lean_mkAppN(v___x_1090_, v_zs1_1100_);
v___x_1108_ = lean_whnf(v_ctorRet1_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
if (lean_ptr_tag(v___x_1108_) == 0)
{
lean_object* v_a_1109_; lean_object* v___y_1111_; uint8_t v___x_1122_; 
v_a_1109_ = lean_ctor_get(v___x_1108_, 0);
lean_inc(v_a_1109_);
lean_dec_ref_known(v___x_1108_, 1);
v___x_1122_ = l_Lean_Expr_isApp(v_a_1109_);
if (v___x_1122_ == 0)
{
lean_object* v___x_1123_; 
lean_dec(v_a_1109_);
v___x_1123_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
v___y_1111_ = v___x_1123_;
goto v___jp_1110_;
}
else
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = l_Lean_Expr_getAppNumArgs(v_a_1109_);
v___x_1125_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1124_, v_a_1109_);
lean_dec(v_a_1109_);
lean_dec(v___x_1124_);
v___y_1111_ = v___x_1125_;
goto v___jp_1110_;
}
v___jp_1110_:
{
lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___f_1119_; 
v___x_1112_ = lean_array_get_size(v___y_1111_);
lean_inc(v___x_1091_);
v___x_1113_ = l_Array_toSubarray___redArg(v___y_1111_, v___x_1091_, v___x_1112_);
v___x_1114_ = l_Subarray_copy___redArg(v___x_1113_);
v___x_1115_ = lean_array_push(v___x_1114_, v___x_1107_);
v___x_1116_ = lean_box(v___x_1093_);
v___x_1117_ = lean_box(v___x_1094_);
v___x_1118_ = lean_box(v___x_1095_);
v___f_1119_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed), 18, 11);
lean_closure_set(v___f_1119_, 0, v___x_1090_);
lean_closure_set(v___f_1119_, 1, v___x_1091_);
lean_closure_set(v___f_1119_, 2, v___x_1115_);
lean_closure_set(v___f_1119_, 3, v_motive_1092_);
lean_closure_set(v___f_1119_, 4, v_zs1_1100_);
lean_closure_set(v___f_1119_, 5, v___x_1116_);
lean_closure_set(v___f_1119_, 6, v___x_1117_);
lean_closure_set(v___f_1119_, 7, v___x_1118_);
lean_closure_set(v___f_1119_, 8, v_v_1096_);
lean_closure_set(v___f_1119_, 9, v___x_1097_);
lean_closure_set(v___f_1119_, 10, v___x_1098_);
return l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_1099_, v___f_1119_, v___x_1093_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
}
}
else
{
lean_object* v_a_1126_; uint8_t v_tag_1127_; 
lean_dec_ref(v___x_1107_);
lean_dec_ref(v_zs1_1100_);
lean_dec_ref(v_a_1099_);
lean_dec(v___x_1098_);
lean_dec(v___x_1097_);
lean_dec(v_v_1096_);
lean_dec_ref(v_motive_1092_);
lean_dec(v___x_1091_);
lean_dec_ref(v___x_1090_);
v_a_1126_ = lean_ctor_get(v___x_1108_, 0);
lean_inc(v_a_1126_);
lean_dec_ref_known(v___x_1108_, 1);
v_tag_1127_ = 1;
struct lean_results_1 _res = {v_a_1126_, v_tag_1127_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_1128_ = _args[0];
lean_object* v___x_1129_ = _args[1];
lean_object* v_motive_1130_ = _args[2];
lean_object* v___x_1131_ = _args[3];
lean_object* v___x_1132_ = _args[4];
lean_object* v___x_1133_ = _args[5];
lean_object* v_v_1134_ = _args[6];
lean_object* v___x_1135_ = _args[7];
lean_object* v___x_1136_ = _args[8];
lean_object* v_a_1137_ = _args[9];
lean_object* v_zs1_1138_ = _args[10];
lean_object* v_ctorRet1_1139_ = _args[11];
lean_object* v___y_1140_ = _args[12];
lean_object* v___y_1141_ = _args[13];
lean_object* v___y_1142_ = _args[14];
lean_object* v___y_1143_ = _args[15];
lean_object* v___y_1144_ = _args[16];
_start:
{
uint8_t v___x_21351__boxed_1145_; uint8_t v___x_21352__boxed_1146_; uint8_t v___x_21353__boxed_1147_; lean_object* v_res_1148_; 
v___x_21351__boxed_1145_ = lean_unbox(v___x_1131_);
v___x_21352__boxed_1146_ = lean_unbox(v___x_1132_);
v___x_21353__boxed_1147_ = lean_unbox(v___x_1133_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(v___x_1128_, v___x_1129_, v_motive_1130_, v___x_21351__boxed_1145_, v___x_21352__boxed_1146_, v___x_21353__boxed_1147_, v_v_1134_, v___x_1135_, v___x_1136_, v_a_1137_, v_zs1_1138_, v_ctorRet1_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
v_res_1148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1148_, 0, _res.v0);
}
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
return v_res_1148_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(lean_object* v_tail_1149_, lean_object* v_params_1150_, lean_object* v___x_1151_, lean_object* v_motive_1152_, size_t v_sz_1153_, size_t v_i_1154_, lean_object* v_bs_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
uint8_t v___x_1161_; 
v___x_1161_ = lean_usize_dec_lt(v_i_1154_, v_sz_1153_);
if (v___x_1161_ == 0)
{
uint8_t v_tag_1162_; 
lean_dec_ref(v_motive_1152_);
lean_dec(v___x_1151_);
lean_dec(v_tail_1149_);
v_tag_1162_ = 0;
struct lean_results_1 _res = {v_bs_1155_, v_tag_1162_};
return _res;
}
else
{
uint8_t v___x_1163_; uint8_t v___x_1164_; lean_object* v___x_1165_; lean_object* v_v_1166_; lean_object* v___x_1167_; lean_object* v_bs_x27_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1163_ = 0;
v___x_1164_ = 1;
v___x_1165_ = lean_unsigned_to_nat(1u);
v_v_1166_ = lean_array_uget(v_bs_1155_, v_i_1154_);
v___x_1167_ = lean_unsigned_to_nat(0u);
v_bs_x27_1168_ = lean_array_uset(v_bs_1155_, v_i_1154_, v___x_1167_);
v___x_1169_ = lean_usize_to_nat(v_i_1154_);
lean_inc(v_tail_1149_);
lean_inc(v_v_1166_);
v___x_1170_ = l_Lean_mkConst(v_v_1166_, v_tail_1149_);
v___x_1171_ = l_Lean_mkAppN(v___x_1170_, v_params_1150_);
lean_inc_ref(v___x_1171_);
v___x_1172_ = lean_infer_type(v___x_1171_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_);
if (lean_ptr_tag(v___x_1172_) == 0)
{
lean_object* v_a_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___f_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
v_a_1173_ = lean_ctor_get(v___x_1172_, 0);
lean_inc_n(v_a_1173_, 2);
lean_dec_ref_known(v___x_1172_, 1);
v___x_1174_ = lean_box(v___x_1163_);
v___x_1175_ = lean_box(v___x_1161_);
v___x_1176_ = lean_box(v___x_1164_);
lean_inc_ref(v_motive_1152_);
lean_inc(v___x_1151_);
v___f_1177_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed), 17, 10);
lean_closure_set(v___f_1177_, 0, v___x_1171_);
lean_closure_set(v___f_1177_, 1, v___x_1151_);
lean_closure_set(v___f_1177_, 2, v_motive_1152_);
lean_closure_set(v___f_1177_, 3, v___x_1174_);
lean_closure_set(v___f_1177_, 4, v___x_1175_);
lean_closure_set(v___f_1177_, 5, v___x_1176_);
lean_closure_set(v___f_1177_, 6, v_v_1166_);
lean_closure_set(v___f_1177_, 7, v___x_1169_);
lean_closure_set(v___f_1177_, 8, v___x_1165_);
lean_closure_set(v___f_1177_, 9, v_a_1173_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_1173_, v___f_1177_, v___x_1163_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
if (v___y_1179_ == 0)
{
size_t v___x_1180_; size_t v___x_1181_; lean_object* v___x_1182_; 
v___x_1180_ = ((size_t)1ULL);
v___x_1181_ = lean_usize_add(v_i_1154_, v___x_1180_);
v___x_1182_ = lean_array_uset(v_bs_x27_1168_, v_i_1154_, v___y_1178_);
v_i_1154_ = v___x_1181_;
v_bs_1155_ = v___x_1182_;
goto _start;
}
else
{
uint8_t v_tag_1185_; 
lean_dec_ref(v_bs_x27_1168_);
lean_dec_ref(v_motive_1152_);
lean_dec(v___x_1151_);
lean_dec(v_tail_1149_);
v_tag_1185_ = 1;
struct lean_results_1 _res = {v___y_1178_, v_tag_1185_};
return _res;
}
}
else
{
lean_object* v_a_1186_; uint8_t v_tag_1187_; 
lean_dec_ref(v___x_1171_);
lean_dec(v___x_1169_);
lean_dec_ref(v_bs_x27_1168_);
lean_dec(v_v_1166_);
lean_dec_ref(v_motive_1152_);
lean_dec(v___x_1151_);
lean_dec(v_tail_1149_);
v_a_1186_ = lean_ctor_get(v___x_1172_, 0);
lean_inc(v_a_1186_);
lean_dec_ref_known(v___x_1172_, 1);
v_tag_1187_ = 1;
struct lean_results_1 _res = {v_a_1186_, v_tag_1187_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___boxed(lean_object* v_tail_1188_, lean_object* v_params_1189_, lean_object* v___x_1190_, lean_object* v_motive_1191_, lean_object* v_sz_1192_, lean_object* v_i_1193_, lean_object* v_bs_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
size_t v_sz_boxed_1200_; size_t v_i_boxed_1201_; lean_object* v_res_1202_; 
v_sz_boxed_1200_ = lean_unbox_usize(v_sz_1192_);
lean_dec(v_sz_1192_);
v_i_boxed_1201_ = lean_unbox_usize(v_i_1193_);
lean_dec(v_i_1193_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_1188_, v_params_1189_, v___x_1190_, v_motive_1191_, v_sz_boxed_1200_, v_i_boxed_1201_, v_bs_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_);
v_res_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1202_, 0, _res.v0);
}
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec(v___y_1196_);
lean_dec_ref(v___y_1195_);
lean_dec_ref(v_params_1189_);
return v_res_1202_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__2(lean_object* v_ctors_1203_, lean_object* v_indName_1204_, lean_object* v_tail_1205_, lean_object* v_params_1206_, lean_object* v_ism1_1207_, lean_object* v_ism2_1208_, lean_object* v___x_1209_, uint8_t v___x_1210_, uint8_t v___x_1211_, uint8_t v___x_1212_, lean_object* v_name_1213_, lean_object* v___x_1214_, lean_object* v_numParams_1215_, lean_object* v_val_1216_, lean_object* v___x_1217_, lean_object* v___x_1218_, lean_object* v_motive_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___f_1229_; size_t v_sz_1230_; size_t v___x_1231_; lean_object* v___y_1232_; uint8_t v___y_1233_; 
v___x_1225_ = lean_array_mk(v_ctors_1203_);
v___x_1226_ = lean_box(v___x_1210_);
v___x_1227_ = lean_box(v___x_1211_);
v___x_1228_ = lean_box(v___x_1212_);
lean_inc(v_numParams_1215_);
lean_inc_ref(v___x_1225_);
lean_inc_ref(v_motive_1219_);
lean_inc_ref(v_params_1206_);
lean_inc(v_tail_1205_);
v___f_1229_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__1___boxed), 23, 17);
lean_closure_set(v___f_1229_, 0, v_indName_1204_);
lean_closure_set(v___f_1229_, 1, v_tail_1205_);
lean_closure_set(v___f_1229_, 2, v_params_1206_);
lean_closure_set(v___f_1229_, 3, v_ism1_1207_);
lean_closure_set(v___f_1229_, 4, v_ism2_1208_);
lean_closure_set(v___f_1229_, 5, v_motive_1219_);
lean_closure_set(v___f_1229_, 6, v___x_1209_);
lean_closure_set(v___f_1229_, 7, v___x_1226_);
lean_closure_set(v___f_1229_, 8, v___x_1227_);
lean_closure_set(v___f_1229_, 9, v___x_1228_);
lean_closure_set(v___f_1229_, 10, v_name_1213_);
lean_closure_set(v___f_1229_, 11, v___x_1214_);
lean_closure_set(v___f_1229_, 12, v___x_1225_);
lean_closure_set(v___f_1229_, 13, v_numParams_1215_);
lean_closure_set(v___f_1229_, 14, v_val_1216_);
lean_closure_set(v___f_1229_, 15, v___x_1217_);
lean_closure_set(v___f_1229_, 16, v___x_1218_);
v_sz_1230_ = lean_array_size(v___x_1225_);
v___x_1231_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_1205_, v_params_1206_, v_numParams_1215_, v_motive_1219_, v_sz_1230_, v___x_1231_, v___x_1225_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
v___y_1232_ = _res.v0;
v___y_1233_ = _res.v1;
}
lean_dec_ref(v_params_1206_);
if (v___y_1233_ == 0)
{
uint8_t v___x_1234_; 
v___x_1234_ = 0;
return l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(v___y_1232_, v___f_1229_, v___x_1234_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
}
else
{
uint8_t v_tag_1237_; 
lean_dec_ref(v___f_1229_);
v_tag_1237_ = 1;
struct lean_results_1 _res = {v___y_1232_, v_tag_1237_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2___boxed(lean_object** _args){
lean_object* v_ctors_1238_ = _args[0];
lean_object* v_indName_1239_ = _args[1];
lean_object* v_tail_1240_ = _args[2];
lean_object* v_params_1241_ = _args[3];
lean_object* v_ism1_1242_ = _args[4];
lean_object* v_ism2_1243_ = _args[5];
lean_object* v___x_1244_ = _args[6];
lean_object* v___x_1245_ = _args[7];
lean_object* v___x_1246_ = _args[8];
lean_object* v___x_1247_ = _args[9];
lean_object* v_name_1248_ = _args[10];
lean_object* v___x_1249_ = _args[11];
lean_object* v_numParams_1250_ = _args[12];
lean_object* v_val_1251_ = _args[13];
lean_object* v___x_1252_ = _args[14];
lean_object* v___x_1253_ = _args[15];
lean_object* v_motive_1254_ = _args[16];
lean_object* v___y_1255_ = _args[17];
lean_object* v___y_1256_ = _args[18];
lean_object* v___y_1257_ = _args[19];
lean_object* v___y_1258_ = _args[20];
lean_object* v___y_1259_ = _args[21];
_start:
{
uint8_t v___x_21516__boxed_1260_; uint8_t v___x_21517__boxed_1261_; uint8_t v___x_21518__boxed_1262_; lean_object* v_res_1263_; 
v___x_21516__boxed_1260_ = lean_unbox(v___x_1245_);
v___x_21517__boxed_1261_ = lean_unbox(v___x_1246_);
v___x_21518__boxed_1262_ = lean_unbox(v___x_1247_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet___lam__2(v_ctors_1238_, v_indName_1239_, v_tail_1240_, v_params_1241_, v_ism1_1242_, v_ism2_1243_, v___x_1244_, v___x_21516__boxed_1260_, v___x_21517__boxed_1261_, v___x_21518__boxed_1262_, v_name_1248_, v___x_1249_, v_numParams_1250_, v_val_1251_, v___x_1252_, v___x_1253_, v_motive_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_);
v_res_1263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1263_, 0, _res.v0);
}
lean_dec(v___y_1258_);
lean_dec_ref(v___y_1257_);
lean_dec(v___y_1256_);
lean_dec_ref(v___y_1255_);
return v_res_1263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__3(lean_object* v_ism1_1267_, lean_object* v_head_1268_, lean_object* v_ctors_1269_, lean_object* v_indName_1270_, lean_object* v_tail_1271_, lean_object* v_params_1272_, lean_object* v_name_1273_, lean_object* v___x_1274_, lean_object* v_numParams_1275_, lean_object* v_val_1276_, lean_object* v___x_1277_, lean_object* v___x_1278_, lean_object* v_ism2_1279_, lean_object* v_x_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; uint8_t v___x_1288_; uint8_t v___x_1289_; uint8_t v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___f_1294_; lean_object* v___y_1295_; uint8_t v___y_1296_; 
lean_inc_ref(v_ism1_1267_);
v___x_1286_ = l_Array_append___redArg(v_ism1_1267_, v_ism2_1279_);
v___x_1287_ = l_Lean_mkSort(v_head_1268_);
v___x_1288_ = 0;
v___x_1289_ = 1;
v___x_1290_ = 1;
v___x_1291_ = lean_box(v___x_1288_);
v___x_1292_ = lean_box(v___x_1289_);
v___x_1293_ = lean_box(v___x_1290_);
lean_inc_ref(v___x_1286_);
v___f_1294_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__2___boxed), 22, 16);
lean_closure_set(v___f_1294_, 0, v_ctors_1269_);
lean_closure_set(v___f_1294_, 1, v_indName_1270_);
lean_closure_set(v___f_1294_, 2, v_tail_1271_);
lean_closure_set(v___f_1294_, 3, v_params_1272_);
lean_closure_set(v___f_1294_, 4, v_ism1_1267_);
lean_closure_set(v___f_1294_, 5, v_ism2_1279_);
lean_closure_set(v___f_1294_, 6, v___x_1286_);
lean_closure_set(v___f_1294_, 7, v___x_1291_);
lean_closure_set(v___f_1294_, 8, v___x_1292_);
lean_closure_set(v___f_1294_, 9, v___x_1293_);
lean_closure_set(v___f_1294_, 10, v_name_1273_);
lean_closure_set(v___f_1294_, 11, v___x_1274_);
lean_closure_set(v___f_1294_, 12, v_numParams_1275_);
lean_closure_set(v___f_1294_, 13, v_val_1276_);
lean_closure_set(v___f_1294_, 14, v___x_1277_);
lean_closure_set(v___f_1294_, 15, v___x_1278_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1286_, v___x_1287_, v___x_1288_, v___x_1289_, v___x_1289_, v___x_1290_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_);
v___y_1295_ = _res.v0;
v___y_1296_ = _res.v1;
}
lean_dec_ref(v___x_1286_);
if (v___y_1296_ == 0)
{
lean_object* v___x_1297_; uint8_t v___x_1298_; 
v___x_1297_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1));
v___x_1298_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v___x_1297_, v___x_1290_, v___y_1295_, v___f_1294_, v___x_1298_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_);
}
else
{
lean_dec_ref(v___f_1294_);
struct lean_results_1 _res = {v___y_1295_, v___y_1296_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___boxed(lean_object** _args){
lean_object* v_ism1_1301_ = _args[0];
lean_object* v_head_1302_ = _args[1];
lean_object* v_ctors_1303_ = _args[2];
lean_object* v_indName_1304_ = _args[3];
lean_object* v_tail_1305_ = _args[4];
lean_object* v_params_1306_ = _args[5];
lean_object* v_name_1307_ = _args[6];
lean_object* v___x_1308_ = _args[7];
lean_object* v_numParams_1309_ = _args[8];
lean_object* v_val_1310_ = _args[9];
lean_object* v___x_1311_ = _args[10];
lean_object* v___x_1312_ = _args[11];
lean_object* v_ism2_1313_ = _args[12];
lean_object* v_x_1314_ = _args[13];
lean_object* v___y_1315_ = _args[14];
lean_object* v___y_1316_ = _args[15];
lean_object* v___y_1317_ = _args[16];
lean_object* v___y_1318_ = _args[17];
lean_object* v___y_1319_ = _args[18];
_start:
{
lean_object* v_res_1320_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet___lam__3(v_ism1_1301_, v_head_1302_, v_ctors_1303_, v_indName_1304_, v_tail_1305_, v_params_1306_, v_name_1307_, v___x_1308_, v_numParams_1309_, v_val_1310_, v___x_1311_, v___x_1312_, v_ism2_1313_, v_x_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_);
v_res_1320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1320_, 0, _res.v0);
}
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec_ref(v_x_1314_);
return v_res_1320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__4(lean_object* v_head_1321_, lean_object* v_ctors_1322_, lean_object* v_indName_1323_, lean_object* v_tail_1324_, lean_object* v_params_1325_, lean_object* v_name_1326_, lean_object* v___x_1327_, lean_object* v_numParams_1328_, lean_object* v_val_1329_, lean_object* v___x_1330_, lean_object* v___x_1331_, lean_object* v_t_1332_, lean_object* v___x_1333_, lean_object* v_ism1_1334_, lean_object* v_x_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v___f_1341_; uint8_t v___x_1342_; 
v___f_1341_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__3___boxed), 19, 12);
lean_closure_set(v___f_1341_, 0, v_ism1_1334_);
lean_closure_set(v___f_1341_, 1, v_head_1321_);
lean_closure_set(v___f_1341_, 2, v_ctors_1322_);
lean_closure_set(v___f_1341_, 3, v_indName_1323_);
lean_closure_set(v___f_1341_, 4, v_tail_1324_);
lean_closure_set(v___f_1341_, 5, v_params_1325_);
lean_closure_set(v___f_1341_, 6, v_name_1326_);
lean_closure_set(v___f_1341_, 7, v___x_1327_);
lean_closure_set(v___f_1341_, 8, v_numParams_1328_);
lean_closure_set(v___f_1341_, 9, v_val_1329_);
lean_closure_set(v___f_1341_, 10, v___x_1330_);
lean_closure_set(v___f_1341_, 11, v___x_1331_);
v___x_1342_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1332_, v___x_1333_, v___f_1341_, v___x_1342_, v___x_1342_, v___y_1336_, v___y_1337_, v___y_1338_, v___y_1339_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4___boxed(lean_object** _args){
lean_object* v_head_1345_ = _args[0];
lean_object* v_ctors_1346_ = _args[1];
lean_object* v_indName_1347_ = _args[2];
lean_object* v_tail_1348_ = _args[3];
lean_object* v_params_1349_ = _args[4];
lean_object* v_name_1350_ = _args[5];
lean_object* v___x_1351_ = _args[6];
lean_object* v_numParams_1352_ = _args[7];
lean_object* v_val_1353_ = _args[8];
lean_object* v___x_1354_ = _args[9];
lean_object* v___x_1355_ = _args[10];
lean_object* v_t_1356_ = _args[11];
lean_object* v___x_1357_ = _args[12];
lean_object* v_ism1_1358_ = _args[13];
lean_object* v_x_1359_ = _args[14];
lean_object* v___y_1360_ = _args[15];
lean_object* v___y_1361_ = _args[16];
lean_object* v___y_1362_ = _args[17];
lean_object* v___y_1363_ = _args[18];
lean_object* v___y_1364_ = _args[19];
_start:
{
lean_object* v_res_1365_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet___lam__4(v_head_1345_, v_ctors_1346_, v_indName_1347_, v_tail_1348_, v_params_1349_, v_name_1350_, v___x_1351_, v_numParams_1352_, v_val_1353_, v___x_1354_, v___x_1355_, v_t_1356_, v___x_1357_, v_ism1_1358_, v_x_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_);
v_res_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1365_, 0, _res.v0);
}
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec_ref(v_x_1359_);
return v_res_1365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__5(lean_object* v_numIndices_1366_, lean_object* v___x_1367_, lean_object* v_head_1368_, lean_object* v_ctors_1369_, lean_object* v_indName_1370_, lean_object* v_tail_1371_, lean_object* v_params_1372_, lean_object* v_name_1373_, lean_object* v___x_1374_, lean_object* v_numParams_1375_, lean_object* v_val_1376_, lean_object* v___x_1377_, lean_object* v_x_1378_, lean_object* v_t_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___f_1387_; uint8_t v___x_1388_; 
v___x_1385_ = lean_nat_add(v_numIndices_1366_, v___x_1367_);
v___x_1386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1386_, 0, v___x_1385_);
lean_inc_ref(v___x_1386_);
lean_inc_ref(v_t_1379_);
v___f_1387_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__4___boxed), 20, 13);
lean_closure_set(v___f_1387_, 0, v_head_1368_);
lean_closure_set(v___f_1387_, 1, v_ctors_1369_);
lean_closure_set(v___f_1387_, 2, v_indName_1370_);
lean_closure_set(v___f_1387_, 3, v_tail_1371_);
lean_closure_set(v___f_1387_, 4, v_params_1372_);
lean_closure_set(v___f_1387_, 5, v_name_1373_);
lean_closure_set(v___f_1387_, 6, v___x_1374_);
lean_closure_set(v___f_1387_, 7, v_numParams_1375_);
lean_closure_set(v___f_1387_, 8, v_val_1376_);
lean_closure_set(v___f_1387_, 9, v___x_1377_);
lean_closure_set(v___f_1387_, 10, v___x_1367_);
lean_closure_set(v___f_1387_, 11, v_t_1379_);
lean_closure_set(v___f_1387_, 12, v___x_1386_);
v___x_1388_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1379_, v___x_1386_, v___f_1387_, v___x_1388_, v___x_1388_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5___boxed(lean_object** _args){
lean_object* v_numIndices_1391_ = _args[0];
lean_object* v___x_1392_ = _args[1];
lean_object* v_head_1393_ = _args[2];
lean_object* v_ctors_1394_ = _args[3];
lean_object* v_indName_1395_ = _args[4];
lean_object* v_tail_1396_ = _args[5];
lean_object* v_params_1397_ = _args[6];
lean_object* v_name_1398_ = _args[7];
lean_object* v___x_1399_ = _args[8];
lean_object* v_numParams_1400_ = _args[9];
lean_object* v_val_1401_ = _args[10];
lean_object* v___x_1402_ = _args[11];
lean_object* v_x_1403_ = _args[12];
lean_object* v_t_1404_ = _args[13];
lean_object* v___y_1405_ = _args[14];
lean_object* v___y_1406_ = _args[15];
lean_object* v___y_1407_ = _args[16];
lean_object* v___y_1408_ = _args[17];
lean_object* v___y_1409_ = _args[18];
_start:
{
lean_object* v_res_1410_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet___lam__5(v_numIndices_1391_, v___x_1392_, v_head_1393_, v_ctors_1394_, v_indName_1395_, v_tail_1396_, v_params_1397_, v_name_1398_, v___x_1399_, v_numParams_1400_, v_val_1401_, v___x_1402_, v_x_1403_, v_t_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_);
v_res_1410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1410_, 0, _res.v0);
}
lean_dec(v___y_1408_);
lean_dec_ref(v___y_1407_);
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec_ref(v_x_1403_);
lean_dec(v_numIndices_1391_);
return v_res_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__6(lean_object* v_numIndices_1413_, lean_object* v_head_1414_, lean_object* v_ctors_1415_, lean_object* v_indName_1416_, lean_object* v_tail_1417_, lean_object* v_name_1418_, lean_object* v___x_1419_, lean_object* v_numParams_1420_, lean_object* v_val_1421_, lean_object* v___x_1422_, lean_object* v_params_1423_, lean_object* v_t_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_){
_start:
{
lean_object* v___x_1430_; lean_object* v___f_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v___x_1430_ = lean_unsigned_to_nat(1u);
v___f_1431_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__5___boxed), 19, 12);
lean_closure_set(v___f_1431_, 0, v_numIndices_1413_);
lean_closure_set(v___f_1431_, 1, v___x_1430_);
lean_closure_set(v___f_1431_, 2, v_head_1414_);
lean_closure_set(v___f_1431_, 3, v_ctors_1415_);
lean_closure_set(v___f_1431_, 4, v_indName_1416_);
lean_closure_set(v___f_1431_, 5, v_tail_1417_);
lean_closure_set(v___f_1431_, 6, v_params_1423_);
lean_closure_set(v___f_1431_, 7, v_name_1418_);
lean_closure_set(v___f_1431_, 8, v___x_1419_);
lean_closure_set(v___f_1431_, 9, v_numParams_1420_);
lean_closure_set(v___f_1431_, 10, v_val_1421_);
lean_closure_set(v___f_1431_, 11, v___x_1422_);
v___x_1432_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0));
v___x_1433_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1424_, v___x_1432_, v___f_1431_, v___x_1433_, v___x_1433_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6___boxed(lean_object** _args){
lean_object* v_numIndices_1436_ = _args[0];
lean_object* v_head_1437_ = _args[1];
lean_object* v_ctors_1438_ = _args[2];
lean_object* v_indName_1439_ = _args[3];
lean_object* v_tail_1440_ = _args[4];
lean_object* v_name_1441_ = _args[5];
lean_object* v___x_1442_ = _args[6];
lean_object* v_numParams_1443_ = _args[7];
lean_object* v_val_1444_ = _args[8];
lean_object* v___x_1445_ = _args[9];
lean_object* v_params_1446_ = _args[10];
lean_object* v_t_1447_ = _args[11];
lean_object* v___y_1448_ = _args[12];
lean_object* v___y_1449_ = _args[13];
lean_object* v___y_1450_ = _args[14];
lean_object* v___y_1451_ = _args[15];
lean_object* v___y_1452_ = _args[16];
_start:
{
lean_object* v_res_1453_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet___lam__6(v_numIndices_1436_, v_head_1437_, v_ctors_1438_, v_indName_1439_, v_tail_1440_, v_name_1441_, v___x_1442_, v_numParams_1443_, v_val_1444_, v___x_1445_, v_params_1446_, v_t_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v_res_1453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1453_, 0, _res.v0);
}
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
return v_res_1453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet___lam__7(lean_object* v_a_1454_, lean_object* v_declName_1455_, lean_object* v_levelParams_1456_, uint8_t v___x_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v___x_1463_; 
lean_inc_ref(v_a_1454_);
v___x_1463_ = lean_infer_type(v_a_1454_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
if (lean_ptr_tag(v___x_1463_) == 0)
{
lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1476_; 
v_a_1464_ = lean_ctor_get(v___x_1463_, 0);
v_isSharedCheck_1476_ = !lean_is_exclusive(v___x_1463_);
if (v_isSharedCheck_1476_ == 0)
{
v___x_1466_ = v___x_1463_;
v_isShared_1467_ = v_isSharedCheck_1476_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_dec(v___x_1463_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1476_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1468_; lean_object* v___y_1469_; uint8_t v___y_1470_; lean_object* v___x_1472_; 
v___x_1468_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_declName_1455_, v_levelParams_1456_, v_a_1464_, v_a_1454_, v___x_1468_, v___y_1461_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v_isShared_1467_ == 0)
{
lean_ctor_set_tag(v___x_1466_, 1);
lean_ctor_set(v___x_1466_, 0, v___y_1469_);
v___x_1472_ = v___x_1466_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1475_; 
v_reuseFailAlloc_1475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1475_, 0, v___y_1469_);
v___x_1472_ = v_reuseFailAlloc_1475_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
return l_Lean_addDecl(v___x_1472_, v___x_1457_, v___y_1460_, v___y_1461_);
}
}
}
else
{
lean_object* v_a_1477_; uint8_t v_tag_1478_; 
lean_dec(v_levelParams_1456_);
lean_dec(v_declName_1455_);
lean_dec_ref(v_a_1454_);
v_a_1477_ = lean_ctor_get(v___x_1463_, 0);
lean_inc(v_a_1477_);
lean_dec_ref_known(v___x_1463_, 1);
v_tag_1478_ = 1;
struct lean_results_1 _res = {v_a_1477_, v_tag_1478_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7___boxed(lean_object* v_a_1479_, lean_object* v_declName_1480_, lean_object* v_levelParams_1481_, lean_object* v___x_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
uint8_t v___x_21814__boxed_1488_; lean_object* v_res_1489_; 
v___x_21814__boxed_1488_ = lean_unbox(v___x_1482_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet___lam__7(v_a_1479_, v_declName_1480_, v_levelParams_1481_, v___x_21814__boxed_1488_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
v_res_1489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1489_, 0, _res.v0);
}
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(lean_object* v_a_1490_, lean_object* v_a_1491_){
_start:
{
if (!lean_is_scalar(v_a_1490_))
{
lean_object* v_head_1493_; lean_object* v_tail_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1503_; 
v_head_1493_ = lean_ctor_get(v_a_1490_, 0);
v_tail_1494_ = lean_ctor_get(v_a_1490_, 1);
v_isSharedCheck_1503_ = !lean_is_exclusive(v_a_1490_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1496_ = v_a_1490_;
v_isShared_1497_ = v_isSharedCheck_1503_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_tail_1494_);
lean_inc(v_head_1493_);
lean_dec(v_a_1490_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1503_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1498_; lean_object* v___x_1500_; 
v___x_1498_ = l_Lean_mkLevelParam(v_head_1493_);
if (v_isShared_1497_ == 0)
{
lean_ctor_set(v___x_1496_, 1, v_a_1491_);
lean_ctor_set(v___x_1496_, 0, v___x_1498_);
v___x_1500_ = v___x_1496_;
goto v_reusejp_1499_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v___x_1498_);
lean_ctor_set(v_reuseFailAlloc_1502_, 1, v_a_1491_);
v___x_1500_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1499_;
}
v_reusejp_1499_:
{
v_a_1490_ = v_tail_1494_;
v_a_1491_ = v___x_1500_;
goto _start;
}
}
}
else
{
lean_object* v___x_1492_; 
v___x_1492_ = l_List_reverse___redArg(v_a_1491_);
return v___x_1492_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(lean_object* v_msgData_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v___x_1510_; lean_object* v_env_1511_; uint8_t v___x_1512_; lean_object* v_env_1513_; lean_object* v___x_1514_; lean_object* v_toCold_1515_; lean_object* v_mctx_1516_; lean_object* v_lctx_1517_; lean_object* v_options_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; uint8_t v_tag_1521_; 
v___x_1510_ = lean_st_ref_get(v___y_1508_);
v_env_1511_ = lean_ctor_get(v___x_1510_, 0);
lean_inc_ref(v_env_1511_);
lean_dec(v___x_1510_);
v___x_1512_ = 0;
v_env_1513_ = l_Lean_Environment_setRecordingDeps(v_env_1511_, v___x_1512_);
v___x_1514_ = lean_st_ref_get(v___y_1506_);
v_toCold_1515_ = lean_ctor_get(v___y_1507_, 0);
v_mctx_1516_ = lean_ctor_get(v___x_1514_, 0);
lean_inc_ref(v_mctx_1516_);
lean_dec(v___x_1514_);
v_lctx_1517_ = lean_ctor_get(v___y_1505_, 2);
v_options_1518_ = lean_ctor_get(v_toCold_1515_, 2);
lean_inc_ref(v_options_1518_);
lean_inc_ref(v_lctx_1517_);
v___x_1519_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1519_, 0, v_env_1513_);
lean_ctor_set(v___x_1519_, 1, v_mctx_1516_);
lean_ctor_set(v___x_1519_, 2, v_lctx_1517_);
lean_ctor_set(v___x_1519_, 3, v_options_1518_);
v___x_1520_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1519_);
lean_ctor_set(v___x_1520_, 1, v_msgData_1504_);
v_tag_1521_ = 0;
struct lean_results_1 _res = {v___x_1520_, v_tag_1521_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27___boxed(lean_object* v_msgData_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
lean_object* v_res_1528_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(v_msgData_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
v_res_1528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1528_, 0, _res.v0);
}
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
return v_res_1528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(lean_object* v_msg_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_){
_start:
{
lean_object* v_ref_1535_; lean_object* v___y_1536_; uint8_t v___y_1537_; lean_object* v___x_1538_; uint8_t v_tag_1539_; 
v_ref_1535_ = lean_ctor_get(v___y_1532_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(v_msg_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_);
v___y_1536_ = _res.v0;
v___y_1537_ = _res.v1;
}
lean_inc(v_ref_1535_);
v___x_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1538_, 0, v_ref_1535_);
lean_ctor_set(v___x_1538_, 1, v___y_1536_);
v_tag_1539_ = 1;
struct lean_results_1 _res = {v___x_1538_, v_tag_1539_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg___boxed(lean_object* v_msg_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_){
_start:
{
lean_object* v_res_1546_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_);
v_res_1546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1546_, 0, _res.v0);
}
lean_dec(v___y_1544_);
lean_dec_ref(v___y_1543_);
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
return v_res_1546_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(lean_object* v_ref_1547_, lean_object* v_msg_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_){
_start:
{
lean_object* v_toCold_1554_; lean_object* v_currRecDepth_1555_; lean_object* v_ref_1556_; uint16_t v_optionFlags_1557_; uint8_t v_suppressElabErrors_1558_; uint8_t v_checkDeprecated_1559_; uint8_t v_isRecordingDeps_1560_; lean_object* v_ref_1561_; lean_object* v___x_1562_; lean_object* v___y_1563_; uint8_t v___y_1564_; 
v_toCold_1554_ = lean_ctor_get(v___y_1551_, 0);
v_currRecDepth_1555_ = lean_ctor_get(v___y_1551_, 1);
v_ref_1556_ = lean_ctor_get(v___y_1551_, 2);
v_optionFlags_1557_ = lean_ctor_get_uint16(v___y_1551_, sizeof(void*)*3);
v_suppressElabErrors_1558_ = lean_ctor_get_uint8(v___y_1551_, sizeof(void*)*3 + 2);
v_checkDeprecated_1559_ = lean_ctor_get_uint8(v___y_1551_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1560_ = lean_ctor_get_uint8(v___y_1551_, sizeof(void*)*3 + 4);
v_ref_1561_ = l_Lean_replaceRef(v_ref_1547_, v_ref_1556_);
lean_inc(v_currRecDepth_1555_);
lean_inc_ref(v_toCold_1554_);
v___x_1562_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1562_, 0, v_toCold_1554_);
lean_ctor_set(v___x_1562_, 1, v_currRecDepth_1555_);
lean_ctor_set(v___x_1562_, 2, v_ref_1561_);
lean_ctor_set_uint16(v___x_1562_, sizeof(void*)*3, v_optionFlags_1557_);
lean_ctor_set_uint8(v___x_1562_, sizeof(void*)*3 + 2, v_suppressElabErrors_1558_);
lean_ctor_set_uint8(v___x_1562_, sizeof(void*)*3 + 3, v_checkDeprecated_1559_);
lean_ctor_set_uint8(v___x_1562_, sizeof(void*)*3 + 4, v_isRecordingDeps_1560_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_1548_, v___y_1549_, v___y_1550_, v___x_1562_, v___y_1552_);
v___y_1563_ = _res.v0;
v___y_1564_ = _res.v1;
}
lean_dec_ref_known(v___x_1562_, 3);
struct lean_results_1 _res = {v___y_1563_, v___y_1564_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg___boxed(lean_object* v_ref_1565_, lean_object* v_msg_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
lean_object* v_res_1572_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_1565_, v_msg_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_);
v_res_1572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1572_, 0, _res.v0);
}
lean_dec(v___y_1570_);
lean_dec_ref(v___y_1569_);
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec(v_ref_1565_);
return v_res_1572_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0(void){
_start:
{
lean_object* v___x_1573_; lean_object* v___x_1574_; 
v___x_1573_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1573_);
return v___x_1574_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1(void){
_start:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; 
v___x_1575_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0);
v___x_1576_ = lean_unsigned_to_nat(0u);
v___x_1577_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1576_);
lean_ctor_set(v___x_1577_, 1, v___x_1576_);
lean_ctor_set(v___x_1577_, 2, v___x_1576_);
lean_ctor_set(v___x_1577_, 3, v___x_1576_);
lean_ctor_set(v___x_1577_, 4, v___x_1575_);
lean_ctor_set(v___x_1577_, 5, v___x_1575_);
lean_ctor_set(v___x_1577_, 6, v___x_1575_);
lean_ctor_set(v___x_1577_, 7, v___x_1575_);
lean_ctor_set(v___x_1577_, 8, v___x_1575_);
lean_ctor_set(v___x_1577_, 9, v___x_1575_);
lean_ctor_set(v___x_1577_, 10, v___x_1575_);
return v___x_1577_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2(void){
_start:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1578_ = lean_unsigned_to_nat(32u);
v___x_1579_ = lean_mk_empty_array_with_capacity(v___x_1578_);
v___x_1580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1579_);
return v___x_1580_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3(void){
_start:
{
size_t v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; 
v___x_1581_ = ((size_t)5ULL);
v___x_1582_ = lean_unsigned_to_nat(0u);
v___x_1583_ = lean_unsigned_to_nat(32u);
v___x_1584_ = lean_mk_empty_array_with_capacity(v___x_1583_);
v___x_1585_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2);
v___x_1586_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1586_, 0, v___x_1585_);
lean_ctor_set(v___x_1586_, 1, v___x_1584_);
lean_ctor_set(v___x_1586_, 2, v___x_1582_);
lean_ctor_set(v___x_1586_, 3, v___x_1582_);
lean_ctor_set_usize(v___x_1586_, 4, v___x_1581_);
return v___x_1586_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4(void){
_start:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1587_ = lean_box(1);
v___x_1588_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3);
v___x_1589_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0);
v___x_1590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1590_, 0, v___x_1589_);
lean_ctor_set(v___x_1590_, 1, v___x_1588_);
lean_ctor_set(v___x_1590_, 2, v___x_1587_);
return v___x_1590_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6(void){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1592_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__5));
v___x_1593_ = l_Lean_stringToMessageData(v___x_1592_);
return v___x_1593_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__7));
v___x_1596_ = l_Lean_stringToMessageData(v___x_1595_);
return v___x_1596_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10(void){
_start:
{
lean_object* v___x_1598_; lean_object* v___x_1599_; 
v___x_1598_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__9));
v___x_1599_ = l_Lean_stringToMessageData(v___x_1598_);
return v___x_1599_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12(void){
_start:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1601_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__11));
v___x_1602_ = l_Lean_stringToMessageData(v___x_1601_);
return v___x_1602_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14(void){
_start:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1604_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__13));
v___x_1605_ = l_Lean_stringToMessageData(v___x_1604_);
return v___x_1605_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16(void){
_start:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1607_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__15));
v___x_1608_ = l_Lean_stringToMessageData(v___x_1607_);
return v___x_1608_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18(void){
_start:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1610_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__17));
v___x_1611_ = l_Lean_stringToMessageData(v___x_1610_);
return v___x_1611_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20(void){
_start:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1613_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__19));
v___x_1614_ = l_Lean_stringToMessageData(v___x_1613_);
return v___x_1614_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22(void){
_start:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1616_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__21));
v___x_1617_ = l_Lean_stringToMessageData(v___x_1616_);
return v___x_1617_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24(void){
_start:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__23));
v___x_1620_ = l_Lean_stringToMessageData(v___x_1619_);
return v___x_1620_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26(void){
_start:
{
lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1622_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__25));
v___x_1623_ = l_Lean_stringToMessageData(v___x_1622_);
return v___x_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(lean_object* v_msg_1624_, lean_object* v_declHint_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v_env_1630_; uint8_t v___x_1631_; 
v___x_1628_ = lean_box(0);
v___x_1629_ = lean_st_ref_get(v___y_1626_);
v_env_1630_ = lean_ctor_get(v___x_1629_, 0);
lean_inc_ref(v_env_1630_);
lean_dec(v___x_1629_);
v___x_1631_ = l_Lean_Name_isAnonymous(v_declHint_1625_);
if (v___x_1631_ == 0)
{
uint8_t v_isExporting_1632_; 
v_isExporting_1632_ = lean_ctor_get_uint8(v_env_1630_, sizeof(void*)*13);
if (v_isExporting_1632_ == 0)
{
uint8_t v_tag_1633_; 
lean_dec_ref(v_env_1630_);
lean_dec(v_declHint_1625_);
v_tag_1633_ = 0;
struct lean_results_1 _res = {v_msg_1624_, v_tag_1633_};
return _res;
}
else
{
lean_object* v___x_1634_; uint8_t v___x_1635_; 
lean_inc_ref(v_env_1630_);
v___x_1634_ = l_Lean_Environment_setExporting(v_env_1630_, v___x_1631_);
v___x_1635_ = l_Lean_Environment_contains(v___x_1634_, v_declHint_1625_, v_isExporting_1632_);
if (v___x_1635_ == 0)
{
uint8_t v_tag_1636_; 
lean_dec_ref(v___x_1634_);
lean_dec_ref(v_env_1630_);
lean_dec(v_declHint_1625_);
v_tag_1636_ = 0;
struct lean_results_1 _res = {v_msg_1624_, v_tag_1636_};
return _res;
}
else
{
lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v_c_1642_; lean_object* v___x_1643_; 
v___x_1637_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1);
v___x_1638_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4);
v___x_1639_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1634_);
v___x_1640_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1634_);
lean_ctor_set(v___x_1640_, 1, v___x_1637_);
lean_ctor_set(v___x_1640_, 2, v___x_1638_);
lean_ctor_set(v___x_1640_, 3, v___x_1639_);
lean_inc(v_declHint_1625_);
v___x_1641_ = l_Lean_MessageData_ofConstName(v_declHint_1625_, v___x_1631_);
v_c_1642_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1642_, 0, v___x_1640_);
lean_ctor_set(v_c_1642_, 1, v___x_1641_);
v___x_1643_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1634_, v_declHint_1625_);
lean_dec_ref(v___x_1634_);
if (!lean_is_scalar(v___x_1643_))
{
lean_object* v_val_1651_; lean_object* v___x_1652_; lean_object* v_modules_1653_; lean_object* v_moduleNames_1654_; lean_object* v_mod_1655_; uint8_t v___x_1668_; 
v_val_1651_ = lean_ctor_get(v___x_1643_, 0);
lean_inc(v_val_1651_);
lean_dec_ref_known(v___x_1643_, 1);
v___x_1652_ = l_Lean_Environment_header(v_env_1630_);
lean_dec_ref(v_env_1630_);
v_modules_1653_ = lean_ctor_get(v___x_1652_, 3);
lean_inc_ref(v_modules_1653_);
v_moduleNames_1654_ = lean_ctor_get(v___x_1652_, 4);
lean_inc_ref(v_moduleNames_1654_);
lean_dec_ref(v___x_1652_);
v_mod_1655_ = lean_array_get(v___x_1628_, v_moduleNames_1654_, v_val_1651_);
lean_dec_ref(v_moduleNames_1654_);
v___x_1668_ = l_Lean_isPrivateName(v_declHint_1625_);
lean_dec(v_declHint_1625_);
if (v___x_1668_ == 0)
{
lean_object* v___x_1669_; uint8_t v___x_1670_; 
v___x_1669_ = lean_array_get_size(v_modules_1653_);
v___x_1670_ = lean_nat_dec_lt(v_val_1651_, v___x_1669_);
if (v___x_1670_ == 0)
{
lean_dec_ref(v_modules_1653_);
lean_dec(v_val_1651_);
goto v___jp_1656_;
}
else
{
lean_object* v___x_1671_; lean_object* v_toImport_1672_; uint8_t v_isExported_1673_; 
v___x_1671_ = lean_array_fget(v_modules_1653_, v_val_1651_);
lean_dec(v_val_1651_);
lean_dec_ref(v_modules_1653_);
v_toImport_1672_ = lean_ctor_get(v___x_1671_, 0);
lean_inc_ref(v_toImport_1672_);
lean_dec(v___x_1671_);
v_isExported_1673_ = lean_ctor_get_uint8(v_toImport_1672_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1672_);
if (v_isExported_1673_ == 0)
{
goto v___jp_1656_;
}
else
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; uint8_t v_tag_1687_; 
v___x_1674_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16);
v___x_1675_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1675_, 0, v___x_1674_);
lean_ctor_set(v___x_1675_, 1, v_c_1642_);
v___x_1676_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18);
v___x_1677_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1675_);
lean_ctor_set(v___x_1677_, 1, v___x_1676_);
v___x_1678_ = l_Lean_MessageData_ofName(v_mod_1655_);
lean_inc_ref(v___x_1678_);
v___x_1679_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1679_, 0, v___x_1677_);
lean_ctor_set(v___x_1679_, 1, v___x_1678_);
v___x_1680_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20);
v___x_1681_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1681_, 0, v___x_1679_);
lean_ctor_set(v___x_1681_, 1, v___x_1680_);
v___x_1682_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1681_);
lean_ctor_set(v___x_1682_, 1, v___x_1678_);
v___x_1683_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22);
v___x_1684_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1684_, 0, v___x_1682_);
lean_ctor_set(v___x_1684_, 1, v___x_1683_);
v___x_1685_ = l_Lean_MessageData_note(v___x_1684_);
v___x_1686_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1686_, 0, v_msg_1624_);
lean_ctor_set(v___x_1686_, 1, v___x_1685_);
v_tag_1687_ = 0;
struct lean_results_1 _res = {v___x_1686_, v_tag_1687_};
return _res;
}
}
}
else
{
lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v_tag_1698_; 
lean_dec_ref(v_modules_1653_);
lean_dec(v_val_1651_);
v___x_1688_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6);
v___x_1689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1689_, 0, v___x_1688_);
lean_ctor_set(v___x_1689_, 1, v_c_1642_);
v___x_1690_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24);
v___x_1691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1689_);
lean_ctor_set(v___x_1691_, 1, v___x_1690_);
v___x_1692_ = l_Lean_MessageData_ofName(v_mod_1655_);
v___x_1693_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1691_);
lean_ctor_set(v___x_1693_, 1, v___x_1692_);
v___x_1694_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26);
v___x_1695_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1693_);
lean_ctor_set(v___x_1695_, 1, v___x_1694_);
v___x_1696_ = l_Lean_MessageData_note(v___x_1695_);
v___x_1697_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1697_, 0, v_msg_1624_);
lean_ctor_set(v___x_1697_, 1, v___x_1696_);
v_tag_1698_ = 0;
struct lean_results_1 _res = {v___x_1697_, v_tag_1698_};
return _res;
}
v___jp_1656_:
{
lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v_tag_1667_; 
v___x_1657_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10);
v___x_1658_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1657_);
lean_ctor_set(v___x_1658_, 1, v_c_1642_);
v___x_1659_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12);
v___x_1660_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1658_);
lean_ctor_set(v___x_1660_, 1, v___x_1659_);
v___x_1661_ = l_Lean_MessageData_ofName(v_mod_1655_);
v___x_1662_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1660_);
lean_ctor_set(v___x_1662_, 1, v___x_1661_);
v___x_1663_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14);
v___x_1664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1662_);
lean_ctor_set(v___x_1664_, 1, v___x_1663_);
v___x_1665_ = l_Lean_MessageData_note(v___x_1664_);
v___x_1666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1666_, 0, v_msg_1624_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
v_tag_1667_ = 0;
struct lean_results_1 _res = {v___x_1666_, v_tag_1667_};
return _res;
}
}
else
{
lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; uint8_t v_tag_1650_; 
lean_dec_ref(v_env_1630_);
lean_dec(v_declHint_1625_);
v___x_1644_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6);
v___x_1645_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1644_);
lean_ctor_set(v___x_1645_, 1, v_c_1642_);
v___x_1646_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8);
v___x_1647_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1647_, 0, v___x_1645_);
lean_ctor_set(v___x_1647_, 1, v___x_1646_);
v___x_1648_ = l_Lean_MessageData_note(v___x_1647_);
v___x_1649_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1649_, 0, v_msg_1624_);
lean_ctor_set(v___x_1649_, 1, v___x_1648_);
v_tag_1650_ = 0;
struct lean_results_1 _res = {v___x_1649_, v_tag_1650_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1699_; 
lean_dec_ref(v_env_1630_);
lean_dec(v_declHint_1625_);
v_tag_1699_ = 0;
struct lean_results_1 _res = {v_msg_1624_, v_tag_1699_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___boxed(lean_object* v_msg_1700_, lean_object* v_declHint_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_){
_start:
{
lean_object* v_res_1704_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_1700_, v_declHint_1701_, v___y_1702_);
v_res_1704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1704_, 0, _res.v0);
}
lean_dec(v___y_1702_);
return v_res_1704_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(lean_object* v_msg_1705_, lean_object* v_declHint_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_){
_start:
{
lean_object* v___y_1712_; uint8_t v___y_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; uint8_t v_tag_1716_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_1705_, v_declHint_1706_, v___y_1710_);
v___y_1712_ = _res.v0;
v___y_1713_ = _res.v1;
}
v___x_1714_ = l_Lean_unknownIdentifierMessageTag;
v___x_1715_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1714_);
lean_ctor_set(v___x_1715_, 1, v___y_1712_);
v_tag_1716_ = 0;
struct lean_results_1 _res = {v___x_1715_, v_tag_1716_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25___boxed(lean_object* v_msg_1717_, lean_object* v_declHint_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_){
_start:
{
lean_object* v_res_1724_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(v_msg_1717_, v_declHint_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
v_res_1724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1724_, 0, _res.v0);
}
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec_ref(v___y_1719_);
return v_res_1724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(lean_object* v_ref_1725_, lean_object* v_msg_1726_, lean_object* v_declHint_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_){
_start:
{
lean_object* v___y_1733_; uint8_t v___y_1734_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(v_msg_1726_, v_declHint_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_);
v___y_1733_ = _res.v0;
v___y_1734_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_1725_, v___y_1733_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg___boxed(lean_object* v_ref_1737_, lean_object* v_msg_1738_, lean_object* v_declHint_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_){
_start:
{
lean_object* v_res_1745_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_1737_, v_msg_1738_, v_declHint_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_);
v_res_1745_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1745_, 0, _res.v0);
}
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v___y_1741_);
lean_dec_ref(v___y_1740_);
lean_dec(v_ref_1737_);
return v_res_1745_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1747_; lean_object* v___x_1748_; 
v___x_1747_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0));
v___x_1748_ = l_Lean_stringToMessageData(v___x_1747_);
return v___x_1748_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; 
v___x_1750_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2));
v___x_1751_ = l_Lean_stringToMessageData(v___x_1750_);
return v___x_1751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(lean_object* v_ref_1752_, lean_object* v_constName_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_){
_start:
{
lean_object* v___x_1759_; uint8_t v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___x_1759_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1);
v___x_1760_ = 0;
lean_inc(v_constName_1753_);
v___x_1761_ = l_Lean_MessageData_ofConstName(v_constName_1753_, v___x_1760_);
v___x_1762_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1759_);
lean_ctor_set(v___x_1762_, 1, v___x_1761_);
v___x_1763_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3);
v___x_1764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1764_, 0, v___x_1762_);
lean_ctor_set(v___x_1764_, 1, v___x_1763_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_1752_, v___x_1764_, v_constName_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___boxed(lean_object* v_ref_1767_, lean_object* v_constName_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_){
_start:
{
lean_object* v_res_1774_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_1767_, v_constName_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_);
v_res_1774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1774_, 0, _res.v0);
}
lean_dec(v___y_1772_);
lean_dec_ref(v___y_1771_);
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v_ref_1767_);
return v_res_1774_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(lean_object* v_constName_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_){
_start:
{
lean_object* v_ref_1781_; 
v_ref_1781_ = lean_ctor_get(v___y_1778_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_1781_, v_constName_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_){
_start:
{
lean_object* v_res_1790_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_);
v_res_1790_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1790_, 0, _res.v0);
}
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
lean_dec(v___y_1786_);
lean_dec_ref(v___y_1785_);
return v_res_1790_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(lean_object* v_constName_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_){
_start:
{
lean_object* v___x_1797_; lean_object* v_env_1798_; uint8_t v___x_1799_; lean_object* v___x_1800_; 
v___x_1797_ = lean_st_ref_get(v___y_1795_);
v_env_1798_ = lean_ctor_get(v___x_1797_, 0);
lean_inc_ref(v_env_1798_);
lean_dec(v___x_1797_);
v___x_1799_ = 0;
v___x_1800_ = l_Lean_Environment_findConstVal_x3f(v_env_1798_, v_constName_1791_, v___x_1799_);
lean_dec_ref(v_env_1798_);
if (!lean_is_scalar(v___x_1800_))
{
lean_object* v_val_1803_; uint8_t v_tag_1804_; 
lean_dec(v_constName_1791_);
v_val_1803_ = lean_ctor_get(v___x_1800_, 0);
lean_inc(v_val_1803_);
lean_dec_ref_known(v___x_1800_, 1);
v_tag_1804_ = 0;
struct lean_results_1 _res = {v_val_1803_, v_tag_1804_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1___boxed(lean_object* v_constName_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_){
_start:
{
lean_object* v_res_1811_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v_constName_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_);
v_res_1811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1811_, 0, _res.v0);
}
lean_dec(v___y_1809_);
lean_dec_ref(v___y_1808_);
lean_dec(v___y_1807_);
lean_dec_ref(v___y_1806_);
return v_res_1811_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0(void){
_start:
{
lean_object* v___x_1812_; lean_object* v___x_1813_; 
v___x_1812_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1813_, 0, v___x_1812_);
return v___x_1813_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg(){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___boxed(lean_object* v___dummy_1816_){
_start:
{
lean_object* v_res_1817_; 
v_res_1817_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg();
return v_res_1817_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(lean_object* v___y_1818_, uint8_t v_isExporting_1819_, lean_object* v___x_1820_, lean_object* v___y_1821_, lean_object* v___x_1822_, lean_object* v_a_x3f_1823_){
_start:
{
lean_object* v___x_1825_; lean_object* v_env_1826_; lean_object* v_nextMacroScope_1827_; lean_object* v_ngen_1828_; lean_object* v_auxDeclNGen_1829_; lean_object* v_traceState_1830_; lean_object* v_recordedDeps_1831_; lean_object* v_messages_1832_; lean_object* v_infoState_1833_; lean_object* v_snapshotTasks_1834_; lean_object* v___x_1836_; uint8_t v_isShared_1837_; uint8_t v_isSharedCheck_1859_; 
v___x_1825_ = lean_st_ref_take(v___y_1818_);
v_env_1826_ = lean_ctor_get(v___x_1825_, 0);
v_nextMacroScope_1827_ = lean_ctor_get(v___x_1825_, 1);
v_ngen_1828_ = lean_ctor_get(v___x_1825_, 2);
v_auxDeclNGen_1829_ = lean_ctor_get(v___x_1825_, 3);
v_traceState_1830_ = lean_ctor_get(v___x_1825_, 4);
v_recordedDeps_1831_ = lean_ctor_get(v___x_1825_, 6);
v_messages_1832_ = lean_ctor_get(v___x_1825_, 7);
v_infoState_1833_ = lean_ctor_get(v___x_1825_, 8);
v_snapshotTasks_1834_ = lean_ctor_get(v___x_1825_, 9);
v_isSharedCheck_1859_ = !lean_is_exclusive(v___x_1825_);
if (v_isSharedCheck_1859_ == 0)
{
lean_object* v_unused_1860_; 
v_unused_1860_ = lean_ctor_get(v___x_1825_, 5);
lean_dec(v_unused_1860_);
v___x_1836_ = v___x_1825_;
v_isShared_1837_ = v_isSharedCheck_1859_;
goto v_resetjp_1835_;
}
else
{
lean_inc(v_snapshotTasks_1834_);
lean_inc(v_infoState_1833_);
lean_inc(v_messages_1832_);
lean_inc(v_recordedDeps_1831_);
lean_inc(v_traceState_1830_);
lean_inc(v_auxDeclNGen_1829_);
lean_inc(v_ngen_1828_);
lean_inc(v_nextMacroScope_1827_);
lean_inc(v_env_1826_);
lean_dec(v___x_1825_);
v___x_1836_ = lean_box(0);
v_isShared_1837_ = v_isSharedCheck_1859_;
goto v_resetjp_1835_;
}
v_resetjp_1835_:
{
lean_object* v___x_1838_; lean_object* v___x_1840_; 
v___x_1838_ = l_Lean_Environment_setExporting(v_env_1826_, v_isExporting_1819_);
if (v_isShared_1837_ == 0)
{
lean_ctor_set(v___x_1836_, 5, v___x_1820_);
lean_ctor_set(v___x_1836_, 0, v___x_1838_);
v___x_1840_ = v___x_1836_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1858_; 
v_reuseFailAlloc_1858_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1858_, 0, v___x_1838_);
lean_ctor_set(v_reuseFailAlloc_1858_, 1, v_nextMacroScope_1827_);
lean_ctor_set(v_reuseFailAlloc_1858_, 2, v_ngen_1828_);
lean_ctor_set(v_reuseFailAlloc_1858_, 3, v_auxDeclNGen_1829_);
lean_ctor_set(v_reuseFailAlloc_1858_, 4, v_traceState_1830_);
lean_ctor_set(v_reuseFailAlloc_1858_, 5, v___x_1820_);
lean_ctor_set(v_reuseFailAlloc_1858_, 6, v_recordedDeps_1831_);
lean_ctor_set(v_reuseFailAlloc_1858_, 7, v_messages_1832_);
lean_ctor_set(v_reuseFailAlloc_1858_, 8, v_infoState_1833_);
lean_ctor_set(v_reuseFailAlloc_1858_, 9, v_snapshotTasks_1834_);
v___x_1840_ = v_reuseFailAlloc_1858_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v_mctx_1843_; lean_object* v_zetaDeltaFVarIds_1844_; lean_object* v_postponed_1845_; lean_object* v_diag_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1856_; 
v___x_1841_ = lean_st_ref_put(v___y_1818_, v___x_1840_);
v___x_1842_ = lean_st_ref_take(v___y_1821_);
v_mctx_1843_ = lean_ctor_get(v___x_1842_, 0);
v_zetaDeltaFVarIds_1844_ = lean_ctor_get(v___x_1842_, 2);
v_postponed_1845_ = lean_ctor_get(v___x_1842_, 3);
v_diag_1846_ = lean_ctor_get(v___x_1842_, 4);
v_isSharedCheck_1856_ = !lean_is_exclusive(v___x_1842_);
if (v_isSharedCheck_1856_ == 0)
{
lean_object* v_unused_1857_; 
v_unused_1857_ = lean_ctor_get(v___x_1842_, 1);
lean_dec(v_unused_1857_);
v___x_1848_ = v___x_1842_;
v_isShared_1849_ = v_isSharedCheck_1856_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_diag_1846_);
lean_inc(v_postponed_1845_);
lean_inc(v_zetaDeltaFVarIds_1844_);
lean_inc(v_mctx_1843_);
lean_dec(v___x_1842_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1856_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___x_1850_; lean_object* v___x_1852_; 
v___x_1850_ = lean_box(0);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 1, v___x_1822_);
v___x_1852_ = v___x_1848_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v_mctx_1843_);
lean_ctor_set(v_reuseFailAlloc_1855_, 1, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1855_, 2, v_zetaDeltaFVarIds_1844_);
lean_ctor_set(v_reuseFailAlloc_1855_, 3, v_postponed_1845_);
lean_ctor_set(v_reuseFailAlloc_1855_, 4, v_diag_1846_);
v___x_1852_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1853_; uint8_t v_tag_1854_; 
v___x_1853_ = lean_st_ref_put(v___y_1821_, v___x_1852_);
v_tag_1854_ = 0;
struct lean_results_1 _res = {v___x_1850_, v_tag_1854_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0___boxed(lean_object* v___y_1861_, lean_object* v_isExporting_1862_, lean_object* v___x_1863_, lean_object* v___y_1864_, lean_object* v___x_1865_, lean_object* v_a_x3f_1866_, lean_object* v___y_1867_){
_start:
{
uint8_t v_isExporting_boxed_1868_; lean_object* v_res_1869_; 
v_isExporting_boxed_1868_ = lean_unbox(v_isExporting_1862_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1861_, v_isExporting_boxed_1868_, v___x_1863_, v___y_1864_, v___x_1865_, v_a_x3f_1866_);
v_res_1869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1869_, 0, _res.v0);
}
lean_dec(v_a_x3f_1866_);
lean_dec(v___y_1864_);
lean_dec(v___y_1861_);
return v_res_1869_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1870_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
return v___x_1871_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1(void){
_start:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1872_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1872_);
lean_ctor_set(v___x_1873_, 1, v___x_1872_);
return v___x_1873_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_1874_; 
v___x_1874_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg();
return v___x_1874_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3(void){
_start:
{
lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v___x_1875_);
return v___x_1876_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1877_ = lean_unsigned_to_nat(0u);
v___x_1878_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1879_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1878_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
lean_ctor_set(v___x_1879_, 2, v___x_1877_);
return v___x_1879_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5(void){
_start:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
v___x_1880_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0);
v___x_1881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1880_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
return v___x_1881_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6(void){
_start:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1882_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0);
v___x_1883_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5);
v___x_1884_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4);
v___x_1885_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3);
v___x_1886_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1887_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
v___x_1888_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1887_);
lean_ctor_set(v___x_1888_, 1, v___x_1886_);
lean_ctor_set(v___x_1888_, 2, v___x_1885_);
lean_ctor_set(v___x_1888_, 3, v___x_1886_);
lean_ctor_set(v___x_1888_, 4, v___x_1886_);
lean_ctor_set(v___x_1888_, 5, v___x_1886_);
lean_ctor_set(v___x_1888_, 6, v___x_1884_);
lean_ctor_set(v___x_1888_, 7, v___x_1883_);
lean_ctor_set(v___x_1888_, 8, v___x_1882_);
return v___x_1888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(lean_object* v_x_1889_, uint8_t v_isExporting_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_){
_start:
{
lean_object* v___x_1896_; lean_object* v_env_1897_; lean_object* v___x_1898_; uint8_t v_isModule_1899_; 
v___x_1896_ = lean_st_ref_get(v___y_1894_);
v_env_1897_ = lean_ctor_get(v___x_1896_, 0);
lean_inc_ref(v_env_1897_);
lean_dec(v___x_1896_);
v___x_1898_ = l_Lean_Environment_header(v_env_1897_);
v_isModule_1899_ = lean_ctor_get_uint8(v___x_1898_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1898_);
if (v_isModule_1899_ == 0)
{
lean_object* v___x_1900_; 
lean_dec_ref(v_env_1897_);
lean_inc(v___y_1894_);
lean_inc_ref(v___y_1893_);
lean_inc(v___y_1892_);
lean_inc_ref(v___y_1891_);
v___x_1900_ = lean_apply_5(v_x_1889_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1900_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1900_);
lean_dec_ref(v___x_1900_);
return _res;
}
else
{
uint8_t v_isExporting_1901_; 
v_isExporting_1901_ = lean_ctor_get_uint8(v_env_1897_, sizeof(void*)*13);
lean_dec_ref(v_env_1897_);
if (v_isExporting_1890_ == 0)
{
if (v_isExporting_1901_ == 0)
{
lean_object* v___x_1956_; 
lean_inc(v___y_1894_);
lean_inc_ref(v___y_1893_);
lean_inc(v___y_1892_);
lean_inc_ref(v___y_1891_);
v___x_1956_ = lean_apply_5(v_x_1889_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1956_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1956_);
lean_dec_ref(v___x_1956_);
return _res;
}
else
{
goto v___jp_1902_;
}
}
else
{
if (v_isExporting_1901_ == 0)
{
goto v___jp_1902_;
}
else
{
lean_object* v___x_1957_; 
lean_inc(v___y_1894_);
lean_inc_ref(v___y_1893_);
lean_inc(v___y_1892_);
lean_inc_ref(v___y_1891_);
v___x_1957_ = lean_apply_5(v_x_1889_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1957_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1957_);
lean_dec_ref(v___x_1957_);
return _res;
}
}
v___jp_1902_:
{
lean_object* v___x_1903_; lean_object* v_env_1904_; lean_object* v_nextMacroScope_1905_; lean_object* v_ngen_1906_; lean_object* v_auxDeclNGen_1907_; lean_object* v_traceState_1908_; lean_object* v_recordedDeps_1909_; lean_object* v_messages_1910_; lean_object* v_infoState_1911_; lean_object* v_snapshotTasks_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1954_; 
v___x_1903_ = lean_st_ref_take(v___y_1894_);
v_env_1904_ = lean_ctor_get(v___x_1903_, 0);
v_nextMacroScope_1905_ = lean_ctor_get(v___x_1903_, 1);
v_ngen_1906_ = lean_ctor_get(v___x_1903_, 2);
v_auxDeclNGen_1907_ = lean_ctor_get(v___x_1903_, 3);
v_traceState_1908_ = lean_ctor_get(v___x_1903_, 4);
v_recordedDeps_1909_ = lean_ctor_get(v___x_1903_, 6);
v_messages_1910_ = lean_ctor_get(v___x_1903_, 7);
v_infoState_1911_ = lean_ctor_get(v___x_1903_, 8);
v_snapshotTasks_1912_ = lean_ctor_get(v___x_1903_, 9);
v_isSharedCheck_1954_ = !lean_is_exclusive(v___x_1903_);
if (v_isSharedCheck_1954_ == 0)
{
lean_object* v_unused_1955_; 
v_unused_1955_ = lean_ctor_get(v___x_1903_, 5);
lean_dec(v_unused_1955_);
v___x_1914_ = v___x_1903_;
v_isShared_1915_ = v_isSharedCheck_1954_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_snapshotTasks_1912_);
lean_inc(v_infoState_1911_);
lean_inc(v_messages_1910_);
lean_inc(v_recordedDeps_1909_);
lean_inc(v_traceState_1908_);
lean_inc(v_auxDeclNGen_1907_);
lean_inc(v_ngen_1906_);
lean_inc(v_nextMacroScope_1905_);
lean_inc(v_env_1904_);
lean_dec(v___x_1903_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1954_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1919_; 
v___x_1916_ = l_Lean_Environment_setExporting(v_env_1904_, v_isExporting_1890_);
v___x_1917_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 5, v___x_1917_);
lean_ctor_set(v___x_1914_, 0, v___x_1916_);
v___x_1919_ = v___x_1914_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v___x_1916_);
lean_ctor_set(v_reuseFailAlloc_1953_, 1, v_nextMacroScope_1905_);
lean_ctor_set(v_reuseFailAlloc_1953_, 2, v_ngen_1906_);
lean_ctor_set(v_reuseFailAlloc_1953_, 3, v_auxDeclNGen_1907_);
lean_ctor_set(v_reuseFailAlloc_1953_, 4, v_traceState_1908_);
lean_ctor_set(v_reuseFailAlloc_1953_, 5, v___x_1917_);
lean_ctor_set(v_reuseFailAlloc_1953_, 6, v_recordedDeps_1909_);
lean_ctor_set(v_reuseFailAlloc_1953_, 7, v_messages_1910_);
lean_ctor_set(v_reuseFailAlloc_1953_, 8, v_infoState_1911_);
lean_ctor_set(v_reuseFailAlloc_1953_, 9, v_snapshotTasks_1912_);
v___x_1919_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v_mctx_1922_; lean_object* v_zetaDeltaFVarIds_1923_; lean_object* v_postponed_1924_; lean_object* v_diag_1925_; lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1951_; 
v___x_1920_ = lean_st_ref_put(v___y_1894_, v___x_1919_);
v___x_1921_ = lean_st_ref_take(v___y_1892_);
v_mctx_1922_ = lean_ctor_get(v___x_1921_, 0);
v_zetaDeltaFVarIds_1923_ = lean_ctor_get(v___x_1921_, 2);
v_postponed_1924_ = lean_ctor_get(v___x_1921_, 3);
v_diag_1925_ = lean_ctor_get(v___x_1921_, 4);
v_isSharedCheck_1951_ = !lean_is_exclusive(v___x_1921_);
if (v_isSharedCheck_1951_ == 0)
{
lean_object* v_unused_1952_; 
v_unused_1952_ = lean_ctor_get(v___x_1921_, 1);
lean_dec(v_unused_1952_);
v___x_1927_ = v___x_1921_;
v_isShared_1928_ = v_isSharedCheck_1951_;
goto v_resetjp_1926_;
}
else
{
lean_inc(v_diag_1925_);
lean_inc(v_postponed_1924_);
lean_inc(v_zetaDeltaFVarIds_1923_);
lean_inc(v_mctx_1922_);
lean_dec(v___x_1921_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1951_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v___x_1929_; lean_object* v___x_1931_; 
v___x_1929_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_1928_ == 0)
{
lean_ctor_set(v___x_1927_, 1, v___x_1929_);
v___x_1931_ = v___x_1927_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_mctx_1922_);
lean_ctor_set(v_reuseFailAlloc_1950_, 1, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1950_, 2, v_zetaDeltaFVarIds_1923_);
lean_ctor_set(v_reuseFailAlloc_1950_, 3, v_postponed_1924_);
lean_ctor_set(v_reuseFailAlloc_1950_, 4, v_diag_1925_);
v___x_1931_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
lean_object* v___x_1932_; lean_object* v_r_1933_; 
v___x_1932_ = lean_st_ref_put(v___y_1892_, v___x_1931_);
lean_inc(v___y_1894_);
lean_inc_ref(v___y_1893_);
lean_inc(v___y_1892_);
lean_inc_ref(v___y_1891_);
v_r_1933_ = lean_apply_5(v_x_1889_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, lean_box(0));
if (lean_ptr_tag(v_r_1933_) == 0)
{
lean_object* v_a_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1944_; 
v_a_1934_ = lean_ctor_get(v_r_1933_, 0);
v_isSharedCheck_1944_ = !lean_is_exclusive(v_r_1933_);
if (v_isSharedCheck_1944_ == 0)
{
v___x_1936_ = v_r_1933_;
v_isShared_1937_ = v_isSharedCheck_1944_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_a_1934_);
lean_dec(v_r_1933_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1944_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1939_; 
lean_inc(v_a_1934_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set_tag(v___x_1936_, 1);
v___x_1939_ = v___x_1936_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1943_; 
v_reuseFailAlloc_1943_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1943_, 0, v_a_1934_);
v___x_1939_ = v_reuseFailAlloc_1943_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
lean_object* v___y_1940_; uint8_t v___y_1941_; uint8_t v_tag_1942_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1894_, v_isExporting_1901_, v___x_1917_, v___y_1892_, v___x_1929_, v___x_1939_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
lean_dec_ref(v___x_1939_);
lean_dec(v___y_1940_);
v_tag_1942_ = 0;
struct lean_results_1 _res = {v_a_1934_, v_tag_1942_};
return _res;
}
}
}
else
{
lean_object* v_a_1945_; lean_object* v___x_1946_; lean_object* v___y_1947_; uint8_t v___y_1948_; uint8_t v_tag_1949_; 
v_a_1945_ = lean_ctor_get(v_r_1933_, 0);
lean_inc(v_a_1945_);
lean_dec_ref_known(v_r_1933_, 1);
v___x_1946_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1894_, v_isExporting_1901_, v___x_1917_, v___y_1892_, v___x_1929_, v___x_1946_);
v___y_1947_ = _res.v0;
v___y_1948_ = _res.v1;
}
lean_dec(v___y_1947_);
v_tag_1949_ = 1;
struct lean_results_1 _res = {v_a_1945_, v_tag_1949_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___boxed(lean_object* v_x_1958_, lean_object* v_isExporting_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_){
_start:
{
uint8_t v_isExporting_boxed_1965_; lean_object* v_res_1966_; 
v_isExporting_boxed_1965_ = lean_unbox(v_isExporting_1959_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_x_1958_, v_isExporting_boxed_1965_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v_res_1966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1966_, 0, _res.v0);
}
lean_dec(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1960_);
return v_res_1966_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(lean_object* v_declName_1967_, uint8_t v_s_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_){
_start:
{
lean_object* v___x_1972_; lean_object* v_env_1973_; lean_object* v_nextMacroScope_1974_; lean_object* v_ngen_1975_; lean_object* v_auxDeclNGen_1976_; lean_object* v_traceState_1977_; lean_object* v_recordedDeps_1978_; lean_object* v_messages_1979_; lean_object* v_infoState_1980_; lean_object* v_snapshotTasks_1981_; lean_object* v___x_1983_; uint8_t v_isShared_1984_; uint8_t v_isSharedCheck_2010_; 
v___x_1972_ = lean_st_ref_take(v___y_1970_);
v_env_1973_ = lean_ctor_get(v___x_1972_, 0);
v_nextMacroScope_1974_ = lean_ctor_get(v___x_1972_, 1);
v_ngen_1975_ = lean_ctor_get(v___x_1972_, 2);
v_auxDeclNGen_1976_ = lean_ctor_get(v___x_1972_, 3);
v_traceState_1977_ = lean_ctor_get(v___x_1972_, 4);
v_recordedDeps_1978_ = lean_ctor_get(v___x_1972_, 6);
v_messages_1979_ = lean_ctor_get(v___x_1972_, 7);
v_infoState_1980_ = lean_ctor_get(v___x_1972_, 8);
v_snapshotTasks_1981_ = lean_ctor_get(v___x_1972_, 9);
v_isSharedCheck_2010_ = !lean_is_exclusive(v___x_1972_);
if (v_isSharedCheck_2010_ == 0)
{
lean_object* v_unused_2011_; 
v_unused_2011_ = lean_ctor_get(v___x_1972_, 5);
lean_dec(v_unused_2011_);
v___x_1983_ = v___x_1972_;
v_isShared_1984_ = v_isSharedCheck_2010_;
goto v_resetjp_1982_;
}
else
{
lean_inc(v_snapshotTasks_1981_);
lean_inc(v_infoState_1980_);
lean_inc(v_messages_1979_);
lean_inc(v_recordedDeps_1978_);
lean_inc(v_traceState_1977_);
lean_inc(v_auxDeclNGen_1976_);
lean_inc(v_ngen_1975_);
lean_inc(v_nextMacroScope_1974_);
lean_inc(v_env_1973_);
lean_dec(v___x_1972_);
v___x_1983_ = lean_box(0);
v_isShared_1984_ = v_isSharedCheck_2010_;
goto v_resetjp_1982_;
}
v_resetjp_1982_:
{
uint8_t v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1990_; 
v___x_1985_ = 0;
v___x_1986_ = lean_box(0);
v___x_1987_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_1973_, v_declName_1967_, v_s_1968_, v___x_1985_, v___x_1986_);
v___x_1988_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_1984_ == 0)
{
lean_ctor_set(v___x_1983_, 5, v___x_1988_);
lean_ctor_set(v___x_1983_, 0, v___x_1987_);
v___x_1990_ = v___x_1983_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v___x_1987_);
lean_ctor_set(v_reuseFailAlloc_2009_, 1, v_nextMacroScope_1974_);
lean_ctor_set(v_reuseFailAlloc_2009_, 2, v_ngen_1975_);
lean_ctor_set(v_reuseFailAlloc_2009_, 3, v_auxDeclNGen_1976_);
lean_ctor_set(v_reuseFailAlloc_2009_, 4, v_traceState_1977_);
lean_ctor_set(v_reuseFailAlloc_2009_, 5, v___x_1988_);
lean_ctor_set(v_reuseFailAlloc_2009_, 6, v_recordedDeps_1978_);
lean_ctor_set(v_reuseFailAlloc_2009_, 7, v_messages_1979_);
lean_ctor_set(v_reuseFailAlloc_2009_, 8, v_infoState_1980_);
lean_ctor_set(v_reuseFailAlloc_2009_, 9, v_snapshotTasks_1981_);
v___x_1990_ = v_reuseFailAlloc_2009_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v_mctx_1993_; lean_object* v_zetaDeltaFVarIds_1994_; lean_object* v_postponed_1995_; lean_object* v_diag_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2007_; 
v___x_1991_ = lean_st_ref_put(v___y_1970_, v___x_1990_);
v___x_1992_ = lean_st_ref_take(v___y_1969_);
v_mctx_1993_ = lean_ctor_get(v___x_1992_, 0);
v_zetaDeltaFVarIds_1994_ = lean_ctor_get(v___x_1992_, 2);
v_postponed_1995_ = lean_ctor_get(v___x_1992_, 3);
v_diag_1996_ = lean_ctor_get(v___x_1992_, 4);
v_isSharedCheck_2007_ = !lean_is_exclusive(v___x_1992_);
if (v_isSharedCheck_2007_ == 0)
{
lean_object* v_unused_2008_; 
v_unused_2008_ = lean_ctor_get(v___x_1992_, 1);
lean_dec(v_unused_2008_);
v___x_1998_ = v___x_1992_;
v_isShared_1999_ = v_isSharedCheck_2007_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_diag_1996_);
lean_inc(v_postponed_1995_);
lean_inc(v_zetaDeltaFVarIds_1994_);
lean_inc(v_mctx_1993_);
lean_dec(v___x_1992_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2007_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2003_; 
v___x_2000_ = lean_box(0);
v___x_2001_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 1, v___x_2001_);
v___x_2003_ = v___x_1998_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v_mctx_1993_);
lean_ctor_set(v_reuseFailAlloc_2006_, 1, v___x_2001_);
lean_ctor_set(v_reuseFailAlloc_2006_, 2, v_zetaDeltaFVarIds_1994_);
lean_ctor_set(v_reuseFailAlloc_2006_, 3, v_postponed_1995_);
lean_ctor_set(v_reuseFailAlloc_2006_, 4, v_diag_1996_);
v___x_2003_ = v_reuseFailAlloc_2006_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
lean_object* v___x_2004_; uint8_t v_tag_2005_; 
v___x_2004_ = lean_st_ref_put(v___y_1969_, v___x_2003_);
v_tag_2005_ = 0;
struct lean_results_1 _res = {v___x_2000_, v_tag_2005_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___boxed(lean_object* v_declName_2012_, lean_object* v_s_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
uint8_t v_s_boxed_2017_; lean_object* v_res_2018_; 
v_s_boxed_2017_ = lean_unbox(v_s_2013_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2012_, v_s_boxed_2017_, v___y_2014_, v___y_2015_);
v_res_2018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2018_, 0, _res.v0);
}
lean_dec(v___y_2015_);
lean_dec(v___y_2014_);
return v_res_2018_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(lean_object* v_declName_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_){
_start:
{
uint8_t v___x_2025_; 
v___x_2025_ = 0;
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2019_, v___x_2025_, v___y_2021_, v___y_2023_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15___boxed(lean_object* v_declName_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
lean_object* v_res_2034_; 
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(v_declName_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_);
v_res_2034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2034_, 0, _res.v0);
}
lean_dec(v___y_2032_);
lean_dec_ref(v___y_2031_);
lean_dec(v___y_2030_);
lean_dec_ref(v___y_2029_);
return v_res_2034_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(lean_object* v_constName_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
lean_object* v___x_2041_; lean_object* v_env_2042_; uint8_t v___x_2043_; lean_object* v___x_2044_; 
v___x_2041_ = lean_st_ref_get(v___y_2039_);
v_env_2042_ = lean_ctor_get(v___x_2041_, 0);
lean_inc_ref(v_env_2042_);
lean_dec(v___x_2041_);
v___x_2043_ = 0;
v___x_2044_ = l_Lean_Environment_find_x3f(v_env_2042_, v_constName_2035_, v___x_2043_);
lean_dec_ref(v_env_2042_);
if (!lean_is_scalar(v___x_2044_))
{
lean_object* v_val_2047_; uint8_t v_tag_2048_; 
lean_dec(v_constName_2035_);
v_val_2047_ = lean_ctor_get(v___x_2044_, 0);
lean_inc(v_val_2047_);
lean_dec_ref_known(v___x_2044_, 1);
v_tag_2048_ = 0;
struct lean_results_1 _res = {v_val_2047_, v_tag_2048_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_2035_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0___boxed(lean_object* v_constName_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_constName_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
return v_res_2055_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1(void){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2057_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__0));
v___x_2058_ = l_Lean_stringToMessageData(v___x_2057_);
return v___x_2058_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3(void){
_start:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2060_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__2));
v___x_2061_ = l_Lean_stringToMessageData(v___x_2060_);
return v___x_2061_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5(void){
_start:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2063_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__4));
v___x_2064_ = l_Lean_stringToMessageData(v___x_2063_);
return v___x_2064_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7(void){
_start:
{
lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2066_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__6));
v___x_2067_ = l_Lean_stringToMessageData(v___x_2066_);
return v___x_2067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(lean_object* v_attrName_2068_, lean_object* v_declName_2069_, lean_object* v_asyncPrefix_x3f_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_){
_start:
{
lean_object* v___y_2077_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_2070_))
{
lean_object* v_val_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
v_val_2092_ = lean_ctor_get(v_asyncPrefix_x3f_2070_, 0);
lean_inc(v_val_2092_);
lean_dec_ref_known(v_asyncPrefix_x3f_2070_, 1);
v___x_2093_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7);
v___x_2094_ = l_Lean_MessageData_ofName(v_val_2092_);
v___x_2095_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2093_);
lean_ctor_set(v___x_2095_, 1, v___x_2094_);
v___x_2096_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3);
v___x_2097_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2097_, 0, v___x_2095_);
lean_ctor_set(v___x_2097_, 1, v___x_2096_);
v___y_2077_ = v___x_2097_;
goto v___jp_2076_;
}
else
{
lean_object* v___x_2091_; 
v___x_2091_ = l_Lean_MessageData_nil;
v___y_2077_ = v___x_2091_;
goto v___jp_2076_;
}
v___jp_2076_:
{
lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; uint8_t v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; 
v___x_2078_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1);
v___x_2079_ = l_Lean_MessageData_ofName(v_attrName_2068_);
v___x_2080_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2080_, 0, v___x_2078_);
lean_ctor_set(v___x_2080_, 1, v___x_2079_);
v___x_2081_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3);
v___x_2082_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2080_);
lean_ctor_set(v___x_2082_, 1, v___x_2081_);
v___x_2083_ = 0;
v___x_2084_ = l_Lean_MessageData_ofConstName(v_declName_2069_, v___x_2083_);
v___x_2085_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2085_, 0, v___x_2082_);
lean_ctor_set(v___x_2085_, 1, v___x_2084_);
v___x_2086_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5);
v___x_2087_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2085_);
lean_ctor_set(v___x_2087_, 1, v___x_2086_);
v___x_2088_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2088_, 0, v___x_2087_);
lean_ctor_set(v___x_2088_, 1, v___y_2077_);
return l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_2088_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___boxed(lean_object* v_attrName_2098_, lean_object* v_declName_2099_, lean_object* v_asyncPrefix_x3f_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_){
_start:
{
lean_object* v_res_2106_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_attrName_2098_, v_declName_2099_, v_asyncPrefix_x3f_2100_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_);
v_res_2106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2106_, 0, _res.v0);
}
lean_dec(v___y_2104_);
lean_dec_ref(v___y_2103_);
lean_dec(v___y_2102_);
lean_dec_ref(v___y_2101_);
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0(lean_object* v_addEntryFn_2107_, lean_object* v_decl_2108_, lean_object* v_s_2109_){
_start:
{
lean_object* v_importedEntries_2110_; lean_object* v_state_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2119_; 
v_importedEntries_2110_ = lean_ctor_get(v_s_2109_, 0);
v_state_2111_ = lean_ctor_get(v_s_2109_, 1);
v_isSharedCheck_2119_ = !lean_is_exclusive(v_s_2109_);
if (v_isSharedCheck_2119_ == 0)
{
v___x_2113_ = v_s_2109_;
v_isShared_2114_ = v_isSharedCheck_2119_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_state_2111_);
lean_inc(v_importedEntries_2110_);
lean_dec(v_s_2109_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2119_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v_state_2115_; lean_object* v___x_2117_; 
v_state_2115_ = lean_apply_2(v_addEntryFn_2107_, v_state_2111_, v_decl_2108_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 1, v_state_2115_);
v___x_2117_ = v___x_2113_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v_importedEntries_2110_);
lean_ctor_set(v_reuseFailAlloc_2118_, 1, v_state_2115_);
v___x_2117_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
return v___x_2117_;
}
}
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1(void){
_start:
{
lean_object* v___x_2121_; lean_object* v___x_2122_; 
v___x_2121_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0));
v___x_2122_ = l_Lean_stringToMessageData(v___x_2121_);
return v___x_2122_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(lean_object* v_attrName_2123_, lean_object* v_declName_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; uint8_t v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; 
v___x_2130_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1);
v___x_2131_ = l_Lean_MessageData_ofName(v_attrName_2123_);
v___x_2132_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2132_, 0, v___x_2130_);
lean_ctor_set(v___x_2132_, 1, v___x_2131_);
v___x_2133_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3);
v___x_2134_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2132_);
lean_ctor_set(v___x_2134_, 1, v___x_2133_);
v___x_2135_ = 0;
v___x_2136_ = l_Lean_MessageData_ofConstName(v_declName_2124_, v___x_2135_);
v___x_2137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2134_);
lean_ctor_set(v___x_2137_, 1, v___x_2136_);
v___x_2138_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1);
v___x_2139_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2137_);
lean_ctor_set(v___x_2139_, 1, v___x_2138_);
return l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_2139_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___boxed(lean_object* v_attrName_2142_, lean_object* v_declName_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_){
_start:
{
lean_object* v_res_2149_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_attrName_2142_, v_declName_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
v_res_2149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2149_, 0, _res.v0);
}
lean_dec(v___y_2147_);
lean_dec_ref(v___y_2146_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
return v_res_2149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(lean_object* v_attr_2150_, lean_object* v_decl_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_){
_start:
{
lean_object* v___y_2158_; lean_object* v___y_2159_; lean_object* v___y_2160_; lean_object* v___y_2161_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v___y_2165_; lean_object* v___y_2166_; lean_object* v___y_2167_; lean_object* v___y_2168_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v___x_2212_; lean_object* v_env_2213_; lean_object* v___y_2215_; lean_object* v___y_2216_; lean_object* v___y_2217_; lean_object* v___y_2218_; lean_object* v___x_2229_; 
v___x_2212_ = lean_st_ref_get(v___y_2155_);
v_env_2213_ = lean_ctor_get(v___x_2212_, 0);
lean_inc_ref(v_env_2213_);
lean_dec(v___x_2212_);
v___x_2229_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2213_, v_decl_2151_);
if (!lean_is_scalar(v___x_2229_))
{
lean_object* v_attr_2230_; lean_object* v_toAttributeImplCore_2231_; lean_object* v_name_2232_; 
lean_dec_ref_known(v___x_2229_, 1);
lean_dec_ref(v_env_2213_);
v_attr_2230_ = lean_ctor_get(v_attr_2150_, 0);
lean_inc_ref(v_attr_2230_);
lean_dec_ref(v_attr_2150_);
v_toAttributeImplCore_2231_ = lean_ctor_get(v_attr_2230_, 0);
lean_inc_ref(v_toAttributeImplCore_2231_);
lean_dec_ref(v_attr_2230_);
v_name_2232_ = lean_ctor_get(v_toAttributeImplCore_2231_, 1);
lean_inc(v_name_2232_);
lean_dec_ref(v_toAttributeImplCore_2231_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_name_2232_, v_decl_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
}
else
{
v___y_2215_ = v___y_2152_;
v___y_2216_ = v___y_2153_;
v___y_2217_ = v___y_2154_;
v___y_2218_ = v___y_2155_;
goto v___jp_2214_;
}
v___jp_2157_:
{
lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v_mctx_2173_; lean_object* v_zetaDeltaFVarIds_2174_; lean_object* v_postponed_2175_; lean_object* v_diag_2176_; lean_object* v___x_2178_; uint8_t v_isShared_2179_; uint8_t v_isSharedCheck_2187_; 
v___x_2169_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
v___x_2170_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2170_, 0, v___y_2168_);
lean_ctor_set(v___x_2170_, 1, v___y_2165_);
lean_ctor_set(v___x_2170_, 2, v___y_2164_);
lean_ctor_set(v___x_2170_, 3, v___y_2162_);
lean_ctor_set(v___x_2170_, 4, v___y_2161_);
lean_ctor_set(v___x_2170_, 5, v___x_2169_);
lean_ctor_set(v___x_2170_, 6, v___y_2160_);
lean_ctor_set(v___x_2170_, 7, v___y_2159_);
lean_ctor_set(v___x_2170_, 8, v___y_2163_);
lean_ctor_set(v___x_2170_, 9, v___y_2167_);
v___x_2171_ = lean_st_ref_put(v___y_2158_, v___x_2170_);
v___x_2172_ = lean_st_ref_take(v___y_2166_);
v_mctx_2173_ = lean_ctor_get(v___x_2172_, 0);
v_zetaDeltaFVarIds_2174_ = lean_ctor_get(v___x_2172_, 2);
v_postponed_2175_ = lean_ctor_get(v___x_2172_, 3);
v_diag_2176_ = lean_ctor_get(v___x_2172_, 4);
v_isSharedCheck_2187_ = !lean_is_exclusive(v___x_2172_);
if (v_isSharedCheck_2187_ == 0)
{
lean_object* v_unused_2188_; 
v_unused_2188_ = lean_ctor_get(v___x_2172_, 1);
lean_dec(v_unused_2188_);
v___x_2178_ = v___x_2172_;
v_isShared_2179_ = v_isSharedCheck_2187_;
goto v_resetjp_2177_;
}
else
{
lean_inc(v_diag_2176_);
lean_inc(v_postponed_2175_);
lean_inc(v_zetaDeltaFVarIds_2174_);
lean_inc(v_mctx_2173_);
lean_dec(v___x_2172_);
v___x_2178_ = lean_box(0);
v_isShared_2179_ = v_isSharedCheck_2187_;
goto v_resetjp_2177_;
}
v_resetjp_2177_:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2183_; 
v___x_2180_ = lean_box(0);
v___x_2181_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2179_ == 0)
{
lean_ctor_set(v___x_2178_, 1, v___x_2181_);
v___x_2183_ = v___x_2178_;
goto v_reusejp_2182_;
}
else
{
lean_object* v_reuseFailAlloc_2186_; 
v_reuseFailAlloc_2186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2186_, 0, v_mctx_2173_);
lean_ctor_set(v_reuseFailAlloc_2186_, 1, v___x_2181_);
lean_ctor_set(v_reuseFailAlloc_2186_, 2, v_zetaDeltaFVarIds_2174_);
lean_ctor_set(v_reuseFailAlloc_2186_, 3, v_postponed_2175_);
lean_ctor_set(v_reuseFailAlloc_2186_, 4, v_diag_2176_);
v___x_2183_ = v_reuseFailAlloc_2186_;
goto v_reusejp_2182_;
}
v_reusejp_2182_:
{
lean_object* v___x_2184_; uint8_t v_tag_2185_; 
v___x_2184_ = lean_st_ref_put(v___y_2166_, v___x_2183_);
v_tag_2185_ = 0;
struct lean_results_1 _res = {v___x_2180_, v_tag_2185_};
return _res;
}
}
}
v___jp_2189_:
{
lean_object* v___x_2192_; lean_object* v_ext_2193_; lean_object* v_toEnvExtension_2194_; lean_object* v_env_2195_; lean_object* v_nextMacroScope_2196_; lean_object* v_ngen_2197_; lean_object* v_auxDeclNGen_2198_; lean_object* v_traceState_2199_; lean_object* v_recordedDeps_2200_; lean_object* v_messages_2201_; lean_object* v_infoState_2202_; lean_object* v_snapshotTasks_2203_; lean_object* v_addEntryFn_2204_; lean_object* v_asyncMode_2205_; uint8_t v_logWrites_2206_; lean_object* v___f_2207_; uint8_t v___x_2208_; 
v___x_2192_ = lean_st_ref_take(v___y_2191_);
v_ext_2193_ = lean_ctor_get(v_attr_2150_, 1);
lean_inc_ref(v_ext_2193_);
lean_dec_ref(v_attr_2150_);
v_toEnvExtension_2194_ = lean_ctor_get(v_ext_2193_, 0);
lean_inc_ref(v_toEnvExtension_2194_);
v_env_2195_ = lean_ctor_get(v___x_2192_, 0);
lean_inc_ref(v_env_2195_);
v_nextMacroScope_2196_ = lean_ctor_get(v___x_2192_, 1);
lean_inc(v_nextMacroScope_2196_);
v_ngen_2197_ = lean_ctor_get(v___x_2192_, 2);
lean_inc_ref(v_ngen_2197_);
v_auxDeclNGen_2198_ = lean_ctor_get(v___x_2192_, 3);
lean_inc_ref(v_auxDeclNGen_2198_);
v_traceState_2199_ = lean_ctor_get(v___x_2192_, 4);
lean_inc_ref(v_traceState_2199_);
v_recordedDeps_2200_ = lean_ctor_get(v___x_2192_, 6);
lean_inc_ref(v_recordedDeps_2200_);
v_messages_2201_ = lean_ctor_get(v___x_2192_, 7);
lean_inc_ref(v_messages_2201_);
v_infoState_2202_ = lean_ctor_get(v___x_2192_, 8);
lean_inc_ref(v_infoState_2202_);
v_snapshotTasks_2203_ = lean_ctor_get(v___x_2192_, 9);
lean_inc_ref(v_snapshotTasks_2203_);
lean_dec(v___x_2192_);
v_addEntryFn_2204_ = lean_ctor_get(v_ext_2193_, 3);
lean_inc(v_addEntryFn_2204_);
lean_dec_ref(v_ext_2193_);
v_asyncMode_2205_ = lean_ctor_get(v_toEnvExtension_2194_, 2);
lean_inc(v_asyncMode_2205_);
v_logWrites_2206_ = lean_ctor_get_uint8(v_toEnvExtension_2194_, sizeof(void*)*6);
lean_inc(v_decl_2151_);
v___f_2207_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0), 3, 2);
lean_closure_set(v___f_2207_, 0, v_addEntryFn_2204_);
lean_closure_set(v___f_2207_, 1, v_decl_2151_);
v___x_2208_ = 1;
if (v_logWrites_2206_ == 0)
{
lean_object* v___x_2209_; 
v___x_2209_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2194_, v_env_2195_, v___f_2207_, v_asyncMode_2205_, v_decl_2151_, v___x_2208_);
lean_dec(v_asyncMode_2205_);
v___y_2158_ = v___y_2191_;
v___y_2159_ = v_messages_2201_;
v___y_2160_ = v_recordedDeps_2200_;
v___y_2161_ = v_traceState_2199_;
v___y_2162_ = v_auxDeclNGen_2198_;
v___y_2163_ = v_infoState_2202_;
v___y_2164_ = v_ngen_2197_;
v___y_2165_ = v_nextMacroScope_2196_;
v___y_2166_ = v___y_2190_;
v___y_2167_ = v_snapshotTasks_2203_;
v___y_2168_ = v___x_2209_;
goto v___jp_2157_;
}
else
{
lean_object* v___x_2210_; lean_object* v___x_2211_; 
lean_inc_ref(v_toEnvExtension_2194_);
v___x_2210_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2194_, v_env_2195_);
lean_dec_ref(v_env_2195_);
v___x_2211_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2194_, v___x_2210_, v___f_2207_, v_asyncMode_2205_, v_decl_2151_, v___x_2208_);
lean_dec(v_asyncMode_2205_);
v___y_2158_ = v___y_2191_;
v___y_2159_ = v_messages_2201_;
v___y_2160_ = v_recordedDeps_2200_;
v___y_2161_ = v_traceState_2199_;
v___y_2162_ = v_auxDeclNGen_2198_;
v___y_2163_ = v_infoState_2202_;
v___y_2164_ = v_ngen_2197_;
v___y_2165_ = v_nextMacroScope_2196_;
v___y_2166_ = v___y_2190_;
v___y_2167_ = v_snapshotTasks_2203_;
v___y_2168_ = v___x_2211_;
goto v___jp_2157_;
}
}
v___jp_2214_:
{
lean_object* v_ext_2219_; lean_object* v_toEnvExtension_2220_; lean_object* v_attr_2221_; lean_object* v_asyncMode_2222_; uint8_t v___x_2223_; 
v_ext_2219_ = lean_ctor_get(v_attr_2150_, 1);
v_toEnvExtension_2220_ = lean_ctor_get(v_ext_2219_, 0);
v_attr_2221_ = lean_ctor_get(v_attr_2150_, 0);
v_asyncMode_2222_ = lean_ctor_get(v_toEnvExtension_2220_, 2);
lean_inc(v_decl_2151_);
lean_inc_ref(v_env_2213_);
v___x_2223_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2213_, v_decl_2151_, v_asyncMode_2222_);
if (v___x_2223_ == 0)
{
lean_object* v_toAttributeImplCore_2224_; lean_object* v_name_2225_; lean_object* v___x_2226_; 
lean_inc_ref(v_attr_2221_);
lean_dec_ref(v_attr_2150_);
v_toAttributeImplCore_2224_ = lean_ctor_get(v_attr_2221_, 0);
lean_inc_ref(v_toAttributeImplCore_2224_);
lean_dec_ref(v_attr_2221_);
v_name_2225_ = lean_ctor_get(v_toAttributeImplCore_2224_, 1);
lean_inc(v_name_2225_);
lean_dec_ref(v_toAttributeImplCore_2224_);
v___x_2226_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2213_);
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_name_2225_, v_decl_2151_, v___x_2226_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
}
else
{
lean_dec_ref(v_env_2213_);
v___y_2190_ = v___y_2216_;
v___y_2191_ = v___y_2218_;
goto v___jp_2189_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___boxed(lean_object* v_attr_2235_, lean_object* v_decl_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v_res_2242_; 
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v_attr_2235_, v_decl_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_);
v_res_2242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2242_, 0, _res.v0);
}
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec(v___y_2238_);
lean_dec_ref(v___y_2237_);
return v_res_2242_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtorHet___closed__3(void){
_start:
{
lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2246_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__2));
v___x_2247_ = lean_unsigned_to_nat(58u);
v___x_2248_ = lean_unsigned_to_nat(33u);
v___x_2249_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__1));
v___x_2250_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_2251_ = l_mkPanicMessageWithDecl(v___x_2250_, v___x_2249_, v___x_2248_, v___x_2247_, v___x_2246_);
return v___x_2251_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtorHet___closed__5(void){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2253_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__4));
v___x_2254_ = lean_unsigned_to_nat(60u);
v___x_2255_ = lean_unsigned_to_nat(30u);
v___x_2256_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__1));
v___x_2257_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_2258_ = l_mkPanicMessageWithDecl(v___x_2257_, v___x_2256_, v___x_2255_, v___x_2254_, v___x_2253_);
return v___x_2258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtorHet(lean_object* v_declName_2259_, lean_object* v_indName_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_){
_start:
{
lean_object* v___y_2266_; uint8_t v___y_2267_; 
lean_inc(v_indName_2260_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_indName_2260_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
v___y_2266_ = _res.v0;
v___y_2267_ = _res.v1;
}
if (v___y_2267_ == 0)
{
if (lean_obj_tag(v___y_2266_) == 5)
{
lean_object* v_val_2268_; lean_object* v___x_2270_; uint8_t v_isShared_2271_; uint8_t v_isSharedCheck_2448_; 
v_val_2268_ = lean_ctor_get(v___y_2266_, 0);
v_isSharedCheck_2448_ = !lean_is_exclusive(v___y_2266_);
if (v_isSharedCheck_2448_ == 0)
{
v___x_2270_ = v___y_2266_;
v_isShared_2271_ = v_isSharedCheck_2448_;
goto v_resetjp_2269_;
}
else
{
lean_inc(v_val_2268_);
lean_dec(v___y_2266_);
v___x_2270_ = lean_box(0);
v_isShared_2271_ = v_isSharedCheck_2448_;
goto v_resetjp_2269_;
}
v_resetjp_2269_:
{
lean_object* v___x_2272_; lean_object* v___y_2273_; uint8_t v___y_2274_; 
lean_inc(v_indName_2260_);
v___x_2272_ = l_Lean_mkCasesOnName(v_indName_2260_);
lean_inc(v___x_2272_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v___x_2272_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
v___y_2273_ = _res.v0;
v___y_2274_ = _res.v1;
}
if (v___y_2274_ == 0)
{
lean_object* v_name_2275_; lean_object* v_levelParams_2276_; lean_object* v_type_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; 
v_name_2275_ = lean_ctor_get(v___y_2273_, 0);
lean_inc(v_name_2275_);
v_levelParams_2276_ = lean_ctor_get(v___y_2273_, 1);
lean_inc_n(v_levelParams_2276_, 2);
v_type_2277_ = lean_ctor_get(v___y_2273_, 2);
lean_inc_ref(v_type_2277_);
lean_dec(v___y_2273_);
v___x_2278_ = lean_box(0);
v___x_2279_ = l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(v_levelParams_2276_, v___x_2278_);
if (lean_obj_tag(v___x_2279_) == 1)
{
lean_object* v_head_2280_; lean_object* v_tail_2281_; lean_object* v_numParams_2282_; lean_object* v_numIndices_2283_; lean_object* v_ctors_2284_; lean_object* v___f_2285_; lean_object* v___x_2287_; 
v_head_2280_ = lean_ctor_get(v___x_2279_, 0);
lean_inc(v_head_2280_);
v_tail_2281_ = lean_ctor_get(v___x_2279_, 1);
lean_inc(v_tail_2281_);
v_numParams_2282_ = lean_ctor_get(v_val_2268_, 1);
lean_inc_n(v_numParams_2282_, 2);
v_numIndices_2283_ = lean_ctor_get(v_val_2268_, 2);
lean_inc(v_numIndices_2283_);
v_ctors_2284_ = lean_ctor_get(v_val_2268_, 4);
lean_inc(v_ctors_2284_);
v___f_2285_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__6___boxed), 17, 10);
lean_closure_set(v___f_2285_, 0, v_numIndices_2283_);
lean_closure_set(v___f_2285_, 1, v_head_2280_);
lean_closure_set(v___f_2285_, 2, v_ctors_2284_);
lean_closure_set(v___f_2285_, 3, v_indName_2260_);
lean_closure_set(v___f_2285_, 4, v_tail_2281_);
lean_closure_set(v___f_2285_, 5, v_name_2275_);
lean_closure_set(v___f_2285_, 6, v___x_2279_);
lean_closure_set(v___f_2285_, 7, v_numParams_2282_);
lean_closure_set(v___f_2285_, 8, v_val_2268_);
lean_closure_set(v___f_2285_, 9, v___x_2272_);
if (v_isShared_2271_ == 0)
{
lean_ctor_set_tag(v___x_2270_, 1);
lean_ctor_set(v___x_2270_, 0, v_numParams_2282_);
v___x_2287_ = v___x_2270_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v_numParams_2282_);
v___x_2287_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
uint8_t v___x_2288_; lean_object* v___y_2289_; uint8_t v___y_2290_; 
v___x_2288_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_2277_, v___x_2287_, v___f_2285_, v___x_2288_, v___x_2288_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
v___y_2289_ = _res.v0;
v___y_2290_ = _res.v1;
}
if (v___y_2290_ == 0)
{
lean_object* v___x_2291_; lean_object* v___f_2292_; uint8_t v___y_2294_; uint8_t v___x_2440_; 
v___x_2291_ = lean_box(v___x_2288_);
lean_inc(v_declName_2259_);
v___f_2292_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__7___boxed), 9, 4);
lean_closure_set(v___f_2292_, 0, v___y_2289_);
lean_closure_set(v___f_2292_, 1, v_declName_2259_);
lean_closure_set(v___f_2292_, 2, v_levelParams_2276_);
lean_closure_set(v___f_2292_, 3, v___x_2291_);
v___x_2440_ = l_Lean_isPrivateName(v_declName_2259_);
if (v___x_2440_ == 0)
{
uint8_t v___x_2441_; 
v___x_2441_ = 1;
v___y_2294_ = v___x_2441_;
goto v___jp_2293_;
}
else
{
v___y_2294_ = v___x_2288_;
goto v___jp_2293_;
}
v___jp_2293_:
{
lean_object* v___y_2295_; uint8_t v___y_2296_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v___f_2292_, v___y_2294_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
if (v___y_2296_ == 0)
{
lean_object* v___x_2297_; lean_object* v_env_2298_; lean_object* v_nextMacroScope_2299_; lean_object* v_ngen_2300_; lean_object* v_auxDeclNGen_2301_; lean_object* v_traceState_2302_; lean_object* v_recordedDeps_2303_; lean_object* v_messages_2304_; lean_object* v_infoState_2305_; lean_object* v_snapshotTasks_2306_; lean_object* v___x_2308_; uint8_t v_isShared_2309_; uint8_t v_isSharedCheck_2438_; 
lean_dec(v___y_2295_);
v___x_2297_ = lean_st_ref_take(v_a_2264_);
v_env_2298_ = lean_ctor_get(v___x_2297_, 0);
v_nextMacroScope_2299_ = lean_ctor_get(v___x_2297_, 1);
v_ngen_2300_ = lean_ctor_get(v___x_2297_, 2);
v_auxDeclNGen_2301_ = lean_ctor_get(v___x_2297_, 3);
v_traceState_2302_ = lean_ctor_get(v___x_2297_, 4);
v_recordedDeps_2303_ = lean_ctor_get(v___x_2297_, 6);
v_messages_2304_ = lean_ctor_get(v___x_2297_, 7);
v_infoState_2305_ = lean_ctor_get(v___x_2297_, 8);
v_snapshotTasks_2306_ = lean_ctor_get(v___x_2297_, 9);
v_isSharedCheck_2438_ = !lean_is_exclusive(v___x_2297_);
if (v_isSharedCheck_2438_ == 0)
{
lean_object* v_unused_2439_; 
v_unused_2439_ = lean_ctor_get(v___x_2297_, 5);
lean_dec(v_unused_2439_);
v___x_2308_ = v___x_2297_;
v_isShared_2309_ = v_isSharedCheck_2438_;
goto v_resetjp_2307_;
}
else
{
lean_inc(v_snapshotTasks_2306_);
lean_inc(v_infoState_2305_);
lean_inc(v_messages_2304_);
lean_inc(v_recordedDeps_2303_);
lean_inc(v_traceState_2302_);
lean_inc(v_auxDeclNGen_2301_);
lean_inc(v_ngen_2300_);
lean_inc(v_nextMacroScope_2299_);
lean_inc(v_env_2298_);
lean_dec(v___x_2297_);
v___x_2308_ = lean_box(0);
v_isShared_2309_ = v_isSharedCheck_2438_;
goto v_resetjp_2307_;
}
v_resetjp_2307_:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2313_; 
lean_inc(v_declName_2259_);
v___x_2310_ = l_Lean_Meta_markMatcherLike(v_env_2298_, v_declName_2259_);
v___x_2311_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_2309_ == 0)
{
lean_ctor_set(v___x_2308_, 5, v___x_2311_);
lean_ctor_set(v___x_2308_, 0, v___x_2310_);
v___x_2313_ = v___x_2308_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2437_; 
v_reuseFailAlloc_2437_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2437_, 0, v___x_2310_);
lean_ctor_set(v_reuseFailAlloc_2437_, 1, v_nextMacroScope_2299_);
lean_ctor_set(v_reuseFailAlloc_2437_, 2, v_ngen_2300_);
lean_ctor_set(v_reuseFailAlloc_2437_, 3, v_auxDeclNGen_2301_);
lean_ctor_set(v_reuseFailAlloc_2437_, 4, v_traceState_2302_);
lean_ctor_set(v_reuseFailAlloc_2437_, 5, v___x_2311_);
lean_ctor_set(v_reuseFailAlloc_2437_, 6, v_recordedDeps_2303_);
lean_ctor_set(v_reuseFailAlloc_2437_, 7, v_messages_2304_);
lean_ctor_set(v_reuseFailAlloc_2437_, 8, v_infoState_2305_);
lean_ctor_set(v_reuseFailAlloc_2437_, 9, v_snapshotTasks_2306_);
v___x_2313_ = v_reuseFailAlloc_2437_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v_mctx_2316_; lean_object* v_zetaDeltaFVarIds_2317_; lean_object* v_postponed_2318_; lean_object* v_diag_2319_; lean_object* v___x_2321_; uint8_t v_isShared_2322_; uint8_t v_isSharedCheck_2435_; 
v___x_2314_ = lean_st_ref_put(v_a_2264_, v___x_2313_);
v___x_2315_ = lean_st_ref_take(v_a_2262_);
v_mctx_2316_ = lean_ctor_get(v___x_2315_, 0);
v_zetaDeltaFVarIds_2317_ = lean_ctor_get(v___x_2315_, 2);
v_postponed_2318_ = lean_ctor_get(v___x_2315_, 3);
v_diag_2319_ = lean_ctor_get(v___x_2315_, 4);
v_isSharedCheck_2435_ = !lean_is_exclusive(v___x_2315_);
if (v_isSharedCheck_2435_ == 0)
{
lean_object* v_unused_2436_; 
v_unused_2436_ = lean_ctor_get(v___x_2315_, 1);
lean_dec(v_unused_2436_);
v___x_2321_ = v___x_2315_;
v_isShared_2322_ = v_isSharedCheck_2435_;
goto v_resetjp_2320_;
}
else
{
lean_inc(v_diag_2319_);
lean_inc(v_postponed_2318_);
lean_inc(v_zetaDeltaFVarIds_2317_);
lean_inc(v_mctx_2316_);
lean_dec(v___x_2315_);
v___x_2321_ = lean_box(0);
v_isShared_2322_ = v_isSharedCheck_2435_;
goto v_resetjp_2320_;
}
v_resetjp_2320_:
{
lean_object* v___x_2323_; lean_object* v___x_2325_; 
v___x_2323_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2322_ == 0)
{
lean_ctor_set(v___x_2321_, 1, v___x_2323_);
v___x_2325_ = v___x_2321_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2434_; 
v_reuseFailAlloc_2434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2434_, 0, v_mctx_2316_);
lean_ctor_set(v_reuseFailAlloc_2434_, 1, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2434_, 2, v_zetaDeltaFVarIds_2317_);
lean_ctor_set(v_reuseFailAlloc_2434_, 3, v_postponed_2318_);
lean_ctor_set(v_reuseFailAlloc_2434_, 4, v_diag_2319_);
v___x_2325_ = v_reuseFailAlloc_2434_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v_env_2328_; lean_object* v_nextMacroScope_2329_; lean_object* v_ngen_2330_; lean_object* v_auxDeclNGen_2331_; lean_object* v_traceState_2332_; lean_object* v_recordedDeps_2333_; lean_object* v_messages_2334_; lean_object* v_infoState_2335_; lean_object* v_snapshotTasks_2336_; lean_object* v___x_2338_; uint8_t v_isShared_2339_; uint8_t v_isSharedCheck_2432_; 
v___x_2326_ = lean_st_ref_put(v_a_2262_, v___x_2325_);
v___x_2327_ = lean_st_ref_take(v_a_2264_);
v_env_2328_ = lean_ctor_get(v___x_2327_, 0);
v_nextMacroScope_2329_ = lean_ctor_get(v___x_2327_, 1);
v_ngen_2330_ = lean_ctor_get(v___x_2327_, 2);
v_auxDeclNGen_2331_ = lean_ctor_get(v___x_2327_, 3);
v_traceState_2332_ = lean_ctor_get(v___x_2327_, 4);
v_recordedDeps_2333_ = lean_ctor_get(v___x_2327_, 6);
v_messages_2334_ = lean_ctor_get(v___x_2327_, 7);
v_infoState_2335_ = lean_ctor_get(v___x_2327_, 8);
v_snapshotTasks_2336_ = lean_ctor_get(v___x_2327_, 9);
v_isSharedCheck_2432_ = !lean_is_exclusive(v___x_2327_);
if (v_isSharedCheck_2432_ == 0)
{
lean_object* v_unused_2433_; 
v_unused_2433_ = lean_ctor_get(v___x_2327_, 5);
lean_dec(v_unused_2433_);
v___x_2338_ = v___x_2327_;
v_isShared_2339_ = v_isSharedCheck_2432_;
goto v_resetjp_2337_;
}
else
{
lean_inc(v_snapshotTasks_2336_);
lean_inc(v_infoState_2335_);
lean_inc(v_messages_2334_);
lean_inc(v_recordedDeps_2333_);
lean_inc(v_traceState_2332_);
lean_inc(v_auxDeclNGen_2331_);
lean_inc(v_ngen_2330_);
lean_inc(v_nextMacroScope_2329_);
lean_inc(v_env_2328_);
lean_dec(v___x_2327_);
v___x_2338_ = lean_box(0);
v_isShared_2339_ = v_isSharedCheck_2432_;
goto v_resetjp_2337_;
}
v_resetjp_2337_:
{
lean_object* v___x_2340_; lean_object* v___x_2342_; 
lean_inc(v_declName_2259_);
v___x_2340_ = l_Lean_markAuxRecursor(v_env_2328_, v_declName_2259_);
if (v_isShared_2339_ == 0)
{
lean_ctor_set(v___x_2338_, 5, v___x_2311_);
lean_ctor_set(v___x_2338_, 0, v___x_2340_);
v___x_2342_ = v___x_2338_;
goto v_reusejp_2341_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v___x_2340_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v_nextMacroScope_2329_);
lean_ctor_set(v_reuseFailAlloc_2431_, 2, v_ngen_2330_);
lean_ctor_set(v_reuseFailAlloc_2431_, 3, v_auxDeclNGen_2331_);
lean_ctor_set(v_reuseFailAlloc_2431_, 4, v_traceState_2332_);
lean_ctor_set(v_reuseFailAlloc_2431_, 5, v___x_2311_);
lean_ctor_set(v_reuseFailAlloc_2431_, 6, v_recordedDeps_2333_);
lean_ctor_set(v_reuseFailAlloc_2431_, 7, v_messages_2334_);
lean_ctor_set(v_reuseFailAlloc_2431_, 8, v_infoState_2335_);
lean_ctor_set(v_reuseFailAlloc_2431_, 9, v_snapshotTasks_2336_);
v___x_2342_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2341_;
}
v_reusejp_2341_:
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v_mctx_2345_; lean_object* v_zetaDeltaFVarIds_2346_; lean_object* v_postponed_2347_; lean_object* v_diag_2348_; lean_object* v___x_2350_; uint8_t v_isShared_2351_; uint8_t v_isSharedCheck_2429_; 
v___x_2343_ = lean_st_ref_put(v_a_2264_, v___x_2342_);
v___x_2344_ = lean_st_ref_take(v_a_2262_);
v_mctx_2345_ = lean_ctor_get(v___x_2344_, 0);
v_zetaDeltaFVarIds_2346_ = lean_ctor_get(v___x_2344_, 2);
v_postponed_2347_ = lean_ctor_get(v___x_2344_, 3);
v_diag_2348_ = lean_ctor_get(v___x_2344_, 4);
v_isSharedCheck_2429_ = !lean_is_exclusive(v___x_2344_);
if (v_isSharedCheck_2429_ == 0)
{
lean_object* v_unused_2430_; 
v_unused_2430_ = lean_ctor_get(v___x_2344_, 1);
lean_dec(v_unused_2430_);
v___x_2350_ = v___x_2344_;
v_isShared_2351_ = v_isSharedCheck_2429_;
goto v_resetjp_2349_;
}
else
{
lean_inc(v_diag_2348_);
lean_inc(v_postponed_2347_);
lean_inc(v_zetaDeltaFVarIds_2346_);
lean_inc(v_mctx_2345_);
lean_dec(v___x_2344_);
v___x_2350_ = lean_box(0);
v_isShared_2351_ = v_isSharedCheck_2429_;
goto v_resetjp_2349_;
}
v_resetjp_2349_:
{
lean_object* v___x_2353_; 
if (v_isShared_2351_ == 0)
{
lean_ctor_set(v___x_2350_, 1, v___x_2323_);
v___x_2353_ = v___x_2350_;
goto v_reusejp_2352_;
}
else
{
lean_object* v_reuseFailAlloc_2428_; 
v_reuseFailAlloc_2428_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2428_, 0, v_mctx_2345_);
lean_ctor_set(v_reuseFailAlloc_2428_, 1, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2428_, 2, v_zetaDeltaFVarIds_2346_);
lean_ctor_set(v_reuseFailAlloc_2428_, 3, v_postponed_2347_);
lean_ctor_set(v_reuseFailAlloc_2428_, 4, v_diag_2348_);
v___x_2353_ = v_reuseFailAlloc_2428_;
goto v_reusejp_2352_;
}
v_reusejp_2352_:
{
lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v_env_2356_; lean_object* v_nextMacroScope_2357_; lean_object* v_ngen_2358_; lean_object* v_auxDeclNGen_2359_; lean_object* v_traceState_2360_; lean_object* v_recordedDeps_2361_; lean_object* v_messages_2362_; lean_object* v_infoState_2363_; lean_object* v_snapshotTasks_2364_; lean_object* v___x_2366_; uint8_t v_isShared_2367_; uint8_t v_isSharedCheck_2426_; 
v___x_2354_ = lean_st_ref_put(v_a_2262_, v___x_2353_);
v___x_2355_ = lean_st_ref_take(v_a_2264_);
v_env_2356_ = lean_ctor_get(v___x_2355_, 0);
v_nextMacroScope_2357_ = lean_ctor_get(v___x_2355_, 1);
v_ngen_2358_ = lean_ctor_get(v___x_2355_, 2);
v_auxDeclNGen_2359_ = lean_ctor_get(v___x_2355_, 3);
v_traceState_2360_ = lean_ctor_get(v___x_2355_, 4);
v_recordedDeps_2361_ = lean_ctor_get(v___x_2355_, 6);
v_messages_2362_ = lean_ctor_get(v___x_2355_, 7);
v_infoState_2363_ = lean_ctor_get(v___x_2355_, 8);
v_snapshotTasks_2364_ = lean_ctor_get(v___x_2355_, 9);
v_isSharedCheck_2426_ = !lean_is_exclusive(v___x_2355_);
if (v_isSharedCheck_2426_ == 0)
{
lean_object* v_unused_2427_; 
v_unused_2427_ = lean_ctor_get(v___x_2355_, 5);
lean_dec(v_unused_2427_);
v___x_2366_ = v___x_2355_;
v_isShared_2367_ = v_isSharedCheck_2426_;
goto v_resetjp_2365_;
}
else
{
lean_inc(v_snapshotTasks_2364_);
lean_inc(v_infoState_2363_);
lean_inc(v_messages_2362_);
lean_inc(v_recordedDeps_2361_);
lean_inc(v_traceState_2360_);
lean_inc(v_auxDeclNGen_2359_);
lean_inc(v_ngen_2358_);
lean_inc(v_nextMacroScope_2357_);
lean_inc(v_env_2356_);
lean_dec(v___x_2355_);
v___x_2366_ = lean_box(0);
v_isShared_2367_ = v_isSharedCheck_2426_;
goto v_resetjp_2365_;
}
v_resetjp_2365_:
{
lean_object* v___x_2368_; lean_object* v___x_2370_; 
lean_inc(v_declName_2259_);
v___x_2368_ = l_Lean_Meta_addToCompletionBlackList(v_env_2356_, v_declName_2259_);
if (v_isShared_2367_ == 0)
{
lean_ctor_set(v___x_2366_, 5, v___x_2311_);
lean_ctor_set(v___x_2366_, 0, v___x_2368_);
v___x_2370_ = v___x_2366_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v___x_2368_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v_nextMacroScope_2357_);
lean_ctor_set(v_reuseFailAlloc_2425_, 2, v_ngen_2358_);
lean_ctor_set(v_reuseFailAlloc_2425_, 3, v_auxDeclNGen_2359_);
lean_ctor_set(v_reuseFailAlloc_2425_, 4, v_traceState_2360_);
lean_ctor_set(v_reuseFailAlloc_2425_, 5, v___x_2311_);
lean_ctor_set(v_reuseFailAlloc_2425_, 6, v_recordedDeps_2361_);
lean_ctor_set(v_reuseFailAlloc_2425_, 7, v_messages_2362_);
lean_ctor_set(v_reuseFailAlloc_2425_, 8, v_infoState_2363_);
lean_ctor_set(v_reuseFailAlloc_2425_, 9, v_snapshotTasks_2364_);
v___x_2370_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v_mctx_2373_; lean_object* v_zetaDeltaFVarIds_2374_; lean_object* v_postponed_2375_; lean_object* v_diag_2376_; lean_object* v___x_2378_; uint8_t v_isShared_2379_; uint8_t v_isSharedCheck_2423_; 
v___x_2371_ = lean_st_ref_put(v_a_2264_, v___x_2370_);
v___x_2372_ = lean_st_ref_take(v_a_2262_);
v_mctx_2373_ = lean_ctor_get(v___x_2372_, 0);
v_zetaDeltaFVarIds_2374_ = lean_ctor_get(v___x_2372_, 2);
v_postponed_2375_ = lean_ctor_get(v___x_2372_, 3);
v_diag_2376_ = lean_ctor_get(v___x_2372_, 4);
v_isSharedCheck_2423_ = !lean_is_exclusive(v___x_2372_);
if (v_isSharedCheck_2423_ == 0)
{
lean_object* v_unused_2424_; 
v_unused_2424_ = lean_ctor_get(v___x_2372_, 1);
lean_dec(v_unused_2424_);
v___x_2378_ = v___x_2372_;
v_isShared_2379_ = v_isSharedCheck_2423_;
goto v_resetjp_2377_;
}
else
{
lean_inc(v_diag_2376_);
lean_inc(v_postponed_2375_);
lean_inc(v_zetaDeltaFVarIds_2374_);
lean_inc(v_mctx_2373_);
lean_dec(v___x_2372_);
v___x_2378_ = lean_box(0);
v_isShared_2379_ = v_isSharedCheck_2423_;
goto v_resetjp_2377_;
}
v_resetjp_2377_:
{
lean_object* v___x_2381_; 
if (v_isShared_2379_ == 0)
{
lean_ctor_set(v___x_2378_, 1, v___x_2323_);
v___x_2381_ = v___x_2378_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2422_; 
v_reuseFailAlloc_2422_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2422_, 0, v_mctx_2373_);
lean_ctor_set(v_reuseFailAlloc_2422_, 1, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2422_, 2, v_zetaDeltaFVarIds_2374_);
lean_ctor_set(v_reuseFailAlloc_2422_, 3, v_postponed_2375_);
lean_ctor_set(v_reuseFailAlloc_2422_, 4, v_diag_2376_);
v___x_2381_ = v_reuseFailAlloc_2422_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v_env_2384_; lean_object* v_nextMacroScope_2385_; lean_object* v_ngen_2386_; lean_object* v_auxDeclNGen_2387_; lean_object* v_traceState_2388_; lean_object* v_recordedDeps_2389_; lean_object* v_messages_2390_; lean_object* v_infoState_2391_; lean_object* v_snapshotTasks_2392_; lean_object* v___x_2394_; uint8_t v_isShared_2395_; uint8_t v_isSharedCheck_2420_; 
v___x_2382_ = lean_st_ref_put(v_a_2262_, v___x_2381_);
v___x_2383_ = lean_st_ref_take(v_a_2264_);
v_env_2384_ = lean_ctor_get(v___x_2383_, 0);
v_nextMacroScope_2385_ = lean_ctor_get(v___x_2383_, 1);
v_ngen_2386_ = lean_ctor_get(v___x_2383_, 2);
v_auxDeclNGen_2387_ = lean_ctor_get(v___x_2383_, 3);
v_traceState_2388_ = lean_ctor_get(v___x_2383_, 4);
v_recordedDeps_2389_ = lean_ctor_get(v___x_2383_, 6);
v_messages_2390_ = lean_ctor_get(v___x_2383_, 7);
v_infoState_2391_ = lean_ctor_get(v___x_2383_, 8);
v_snapshotTasks_2392_ = lean_ctor_get(v___x_2383_, 9);
v_isSharedCheck_2420_ = !lean_is_exclusive(v___x_2383_);
if (v_isSharedCheck_2420_ == 0)
{
lean_object* v_unused_2421_; 
v_unused_2421_ = lean_ctor_get(v___x_2383_, 5);
lean_dec(v_unused_2421_);
v___x_2394_ = v___x_2383_;
v_isShared_2395_ = v_isSharedCheck_2420_;
goto v_resetjp_2393_;
}
else
{
lean_inc(v_snapshotTasks_2392_);
lean_inc(v_infoState_2391_);
lean_inc(v_messages_2390_);
lean_inc(v_recordedDeps_2389_);
lean_inc(v_traceState_2388_);
lean_inc(v_auxDeclNGen_2387_);
lean_inc(v_ngen_2386_);
lean_inc(v_nextMacroScope_2385_);
lean_inc(v_env_2384_);
lean_dec(v___x_2383_);
v___x_2394_ = lean_box(0);
v_isShared_2395_ = v_isSharedCheck_2420_;
goto v_resetjp_2393_;
}
v_resetjp_2393_:
{
lean_object* v___x_2396_; lean_object* v___x_2398_; 
lean_inc(v_declName_2259_);
v___x_2396_ = l_Lean_addProtected(v_env_2384_, v_declName_2259_);
if (v_isShared_2395_ == 0)
{
lean_ctor_set(v___x_2394_, 5, v___x_2311_);
lean_ctor_set(v___x_2394_, 0, v___x_2396_);
v___x_2398_ = v___x_2394_;
goto v_reusejp_2397_;
}
else
{
lean_object* v_reuseFailAlloc_2419_; 
v_reuseFailAlloc_2419_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2419_, 0, v___x_2396_);
lean_ctor_set(v_reuseFailAlloc_2419_, 1, v_nextMacroScope_2385_);
lean_ctor_set(v_reuseFailAlloc_2419_, 2, v_ngen_2386_);
lean_ctor_set(v_reuseFailAlloc_2419_, 3, v_auxDeclNGen_2387_);
lean_ctor_set(v_reuseFailAlloc_2419_, 4, v_traceState_2388_);
lean_ctor_set(v_reuseFailAlloc_2419_, 5, v___x_2311_);
lean_ctor_set(v_reuseFailAlloc_2419_, 6, v_recordedDeps_2389_);
lean_ctor_set(v_reuseFailAlloc_2419_, 7, v_messages_2390_);
lean_ctor_set(v_reuseFailAlloc_2419_, 8, v_infoState_2391_);
lean_ctor_set(v_reuseFailAlloc_2419_, 9, v_snapshotTasks_2392_);
v___x_2398_ = v_reuseFailAlloc_2419_;
goto v_reusejp_2397_;
}
v_reusejp_2397_:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v_mctx_2401_; lean_object* v_zetaDeltaFVarIds_2402_; lean_object* v_postponed_2403_; lean_object* v_diag_2404_; lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2417_; 
v___x_2399_ = lean_st_ref_put(v_a_2264_, v___x_2398_);
v___x_2400_ = lean_st_ref_take(v_a_2262_);
v_mctx_2401_ = lean_ctor_get(v___x_2400_, 0);
v_zetaDeltaFVarIds_2402_ = lean_ctor_get(v___x_2400_, 2);
v_postponed_2403_ = lean_ctor_get(v___x_2400_, 3);
v_diag_2404_ = lean_ctor_get(v___x_2400_, 4);
v_isSharedCheck_2417_ = !lean_is_exclusive(v___x_2400_);
if (v_isSharedCheck_2417_ == 0)
{
lean_object* v_unused_2418_; 
v_unused_2418_ = lean_ctor_get(v___x_2400_, 1);
lean_dec(v_unused_2418_);
v___x_2406_ = v___x_2400_;
v_isShared_2407_ = v_isSharedCheck_2417_;
goto v_resetjp_2405_;
}
else
{
lean_inc(v_diag_2404_);
lean_inc(v_postponed_2403_);
lean_inc(v_zetaDeltaFVarIds_2402_);
lean_inc(v_mctx_2401_);
lean_dec(v___x_2400_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2417_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
lean_object* v___x_2409_; 
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 1, v___x_2323_);
v___x_2409_ = v___x_2406_;
goto v_reusejp_2408_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_mctx_2401_);
lean_ctor_set(v_reuseFailAlloc_2416_, 1, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2416_, 2, v_zetaDeltaFVarIds_2402_);
lean_ctor_set(v_reuseFailAlloc_2416_, 3, v_postponed_2403_);
lean_ctor_set(v_reuseFailAlloc_2416_, 4, v_diag_2404_);
v___x_2409_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2408_;
}
v_reusejp_2408_:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___y_2412_; uint8_t v___y_2413_; 
v___x_2410_ = lean_st_ref_put(v_a_2262_, v___x_2409_);
v___x_2411_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v_declName_2259_);
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v___x_2411_, v_declName_2259_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
v___y_2412_ = _res.v0;
v___y_2413_ = _res.v1;
}
if (v___y_2413_ == 0)
{
lean_dec(v___y_2412_);
return l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(v_declName_2259_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
}
else
{
lean_dec(v_declName_2259_);
struct lean_results_1 _res = {v___y_2412_, v___y_2413_};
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
}
}
}
}
}
}
else
{
lean_dec(v_declName_2259_);
struct lean_results_1 _res = {v___y_2295_, v___y_2296_};
return _res;
}
}
}
else
{
uint8_t v_tag_2442_; 
lean_dec(v_levelParams_2276_);
lean_dec(v_declName_2259_);
v_tag_2442_ = 1;
struct lean_results_1 _res = {v___y_2289_, v_tag_2442_};
return _res;
}
}
}
else
{
lean_object* v___x_2444_; 
lean_dec(v___x_2279_);
lean_dec_ref(v_type_2277_);
lean_dec(v_levelParams_2276_);
lean_dec(v_name_2275_);
lean_dec(v___x_2272_);
lean_del_object(v___x_2270_);
lean_dec_ref(v_val_2268_);
lean_dec(v_indName_2260_);
lean_dec(v_declName_2259_);
v___x_2444_ = lean_obj_once(&l_Lean_mkCasesOnSameCtorHet___closed__3, &l_Lean_mkCasesOnSameCtorHet___closed__3_once, _init_l_Lean_mkCasesOnSameCtorHet___closed__3);
return l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_2444_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
}
}
else
{
uint8_t v_tag_2447_; 
lean_dec(v___x_2272_);
lean_del_object(v___x_2270_);
lean_dec_ref(v_val_2268_);
lean_dec(v_indName_2260_);
lean_dec(v_declName_2259_);
v_tag_2447_ = 1;
struct lean_results_1 _res = {v___y_2273_, v_tag_2447_};
return _res;
}
}
}
else
{
lean_object* v___x_2449_; 
lean_dec(v___y_2266_);
lean_dec(v_indName_2260_);
lean_dec(v_declName_2259_);
v___x_2449_ = lean_obj_once(&l_Lean_mkCasesOnSameCtorHet___closed__5, &l_Lean_mkCasesOnSameCtorHet___closed__5_once, _init_l_Lean_mkCasesOnSameCtorHet___closed__5);
return l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_2449_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_);
}
}
else
{
uint8_t v_tag_2452_; 
lean_dec(v_indName_2260_);
lean_dec(v_declName_2259_);
v_tag_2452_ = 1;
struct lean_results_1 _res = {v___y_2266_, v_tag_2452_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___boxed(lean_object* v_declName_2453_, lean_object* v_indName_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_){
_start:
{
lean_object* v_res_2460_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet(v_declName_2453_, v_indName_2454_, v_a_2455_, v_a_2456_, v_a_2457_, v_a_2458_);
v_res_2460_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2460_, 0, _res.v0);
}
lean_dec(v_a_2458_);
lean_dec_ref(v_a_2457_);
lean_dec(v_a_2456_);
lean_dec_ref(v_a_2455_);
return v_res_2460_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4(lean_object* v_00_u03b1_2461_, lean_object* v_name_2462_, lean_object* v_type_2463_, lean_object* v_k_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_name_2462_, v_type_2463_, v_k_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___boxed(lean_object* v_00_u03b1_2472_, lean_object* v_name_2473_, lean_object* v_type_2474_, lean_object* v_k_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_){
_start:
{
lean_object* v_res_2481_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4(v_00_u03b1_2472_, v_name_2473_, v_type_2474_, v_k_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v_res_2481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2481_, 0, _res.v0);
}
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
return v_res_2481_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5(lean_object* v_tail_2482_, lean_object* v_params_2483_, lean_object* v_alts_2484_, lean_object* v___x_2485_, lean_object* v_ism2_2486_, lean_object* v_motive_2487_, lean_object* v_val_2488_, lean_object* v_indName_2489_, lean_object* v___x_2490_, lean_object* v___x_2491_, lean_object* v___x_2492_, lean_object* v_as_2493_, size_t v_sz_2494_, size_t v_i_2495_, lean_object* v_bs_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_2482_, v_params_2483_, v_alts_2484_, v___x_2485_, v_ism2_2486_, v_motive_2487_, v_val_2488_, v_indName_2489_, v___x_2490_, v___x_2491_, v___x_2492_, v_sz_2494_, v_i_2495_, v_bs_2496_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___boxed(lean_object** _args){
lean_object* v_tail_2504_ = _args[0];
lean_object* v_params_2505_ = _args[1];
lean_object* v_alts_2506_ = _args[2];
lean_object* v___x_2507_ = _args[3];
lean_object* v_ism2_2508_ = _args[4];
lean_object* v_motive_2509_ = _args[5];
lean_object* v_val_2510_ = _args[6];
lean_object* v_indName_2511_ = _args[7];
lean_object* v___x_2512_ = _args[8];
lean_object* v___x_2513_ = _args[9];
lean_object* v___x_2514_ = _args[10];
lean_object* v_as_2515_ = _args[11];
lean_object* v_sz_2516_ = _args[12];
lean_object* v_i_2517_ = _args[13];
lean_object* v_bs_2518_ = _args[14];
lean_object* v___y_2519_ = _args[15];
lean_object* v___y_2520_ = _args[16];
lean_object* v___y_2521_ = _args[17];
lean_object* v___y_2522_ = _args[18];
lean_object* v___y_2523_ = _args[19];
_start:
{
size_t v_sz_boxed_2524_; size_t v_i_boxed_2525_; lean_object* v_res_2526_; 
v_sz_boxed_2524_ = lean_unbox_usize(v_sz_2516_);
lean_dec(v_sz_2516_);
v_i_boxed_2525_ = lean_unbox_usize(v_i_2517_);
lean_dec(v_i_2517_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5(v_tail_2504_, v_params_2505_, v_alts_2506_, v___x_2507_, v_ism2_2508_, v_motive_2509_, v_val_2510_, v_indName_2511_, v___x_2512_, v___x_2513_, v___x_2514_, v_as_2515_, v_sz_boxed_2524_, v_i_boxed_2525_, v_bs_2518_, v___y_2519_, v___y_2520_, v___y_2521_, v___y_2522_);
v_res_2526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2526_, 0, _res.v0);
}
lean_dec(v___y_2522_);
lean_dec_ref(v___y_2521_);
lean_dec(v___y_2520_);
lean_dec_ref(v___y_2519_);
lean_dec_ref(v_as_2515_);
return v_res_2526_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(lean_object* v_tail_2527_, lean_object* v_params_2528_, lean_object* v___x_2529_, lean_object* v_motive_2530_, lean_object* v_as_2531_, size_t v_sz_2532_, size_t v_i_2533_, lean_object* v_bs_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_2527_, v_params_2528_, v___x_2529_, v_motive_2530_, v_sz_2532_, v_i_2533_, v_bs_2534_, v___y_2535_, v___y_2536_, v___y_2537_, v___y_2538_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___boxed(lean_object* v_tail_2542_, lean_object* v_params_2543_, lean_object* v___x_2544_, lean_object* v_motive_2545_, lean_object* v_as_2546_, lean_object* v_sz_2547_, lean_object* v_i_2548_, lean_object* v_bs_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_){
_start:
{
size_t v_sz_boxed_2555_; size_t v_i_boxed_2556_; lean_object* v_res_2557_; 
v_sz_boxed_2555_ = lean_unbox_usize(v_sz_2547_);
lean_dec(v_sz_2547_);
v_i_boxed_2556_ = lean_unbox_usize(v_i_2548_);
lean_dec(v_i_2548_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(v_tail_2542_, v_params_2543_, v___x_2544_, v_motive_2545_, v_as_2546_, v_sz_boxed_2555_, v_i_boxed_2556_, v_bs_2549_, v___y_2550_, v___y_2551_, v___y_2552_, v___y_2553_);
v_res_2557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2557_, 0, _res.v0);
}
lean_dec(v___y_2553_);
lean_dec_ref(v___y_2552_);
lean_dec(v___y_2551_);
lean_dec_ref(v___y_2550_);
lean_dec_ref(v_as_2546_);
lean_dec_ref(v_params_2543_);
return v_res_2557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11(lean_object* v_00_u03b1_2558_, lean_object* v_x_2559_, uint8_t v_isExporting_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_){
_start:
{
return l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_x_2559_, v_isExporting_2560_, v___y_2561_, v___y_2562_, v___y_2563_, v___y_2564_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___boxed(lean_object* v_00_u03b1_2568_, lean_object* v_x_2569_, lean_object* v_isExporting_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_){
_start:
{
uint8_t v_isExporting_boxed_2576_; lean_object* v_res_2577_; 
v_isExporting_boxed_2576_ = lean_unbox(v_isExporting_2570_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11(v_00_u03b1_2568_, v_x_2569_, v_isExporting_boxed_2576_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_);
v_res_2577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2577_, 0, _res.v0);
}
lean_dec(v___y_2574_);
lean_dec_ref(v___y_2573_);
lean_dec(v___y_2572_);
lean_dec_ref(v___y_2571_);
return v_res_2577_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15(lean_object* v_00_u03b2_2578_){
_start:
{
lean_object* v___x_2579_; 
v___x_2579_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2579_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(){
_start:
{
lean_object* v___x_2581_; 
v___x_2581_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2581_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___boxed(lean_object* v___dummy_2582_){
_start:
{
lean_object* v_res_2583_; 
v_res_2583_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg();
return v_res_2583_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12(lean_object* v_00_u03b2_2584_){
_start:
{
lean_object* v___x_2585_; 
v___x_2585_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2585_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(lean_object* v_00_u03b1_2586_, lean_object* v_constName_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2595_, lean_object* v_constName_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_){
_start:
{
lean_object* v_res_2602_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(v_00_u03b1_2595_, v_constName_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_);
v_res_2602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2602_, 0, _res.v0);
}
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec(v___y_2598_);
lean_dec_ref(v___y_2597_);
return v_res_2602_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(lean_object* v_00_u03b1_2603_, lean_object* v_attrName_2604_, lean_object* v_declName_2605_, lean_object* v_asyncPrefix_x3f_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_){
_start:
{
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_attrName_2604_, v_declName_2605_, v_asyncPrefix_x3f_2606_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___boxed(lean_object* v_00_u03b1_2614_, lean_object* v_attrName_2615_, lean_object* v_declName_2616_, lean_object* v_asyncPrefix_x3f_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_){
_start:
{
lean_object* v_res_2623_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(v_00_u03b1_2614_, v_attrName_2615_, v_declName_2616_, v_asyncPrefix_x3f_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_);
v_res_2623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2623_, 0, _res.v0);
}
lean_dec(v___y_2621_);
lean_dec_ref(v___y_2620_);
lean_dec(v___y_2619_);
lean_dec_ref(v___y_2618_);
return v_res_2623_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(lean_object* v_00_u03b1_2624_, lean_object* v_attrName_2625_, lean_object* v_declName_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_){
_start:
{
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_attrName_2625_, v_declName_2626_, v___y_2627_, v___y_2628_, v___y_2629_, v___y_2630_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___boxed(lean_object* v_00_u03b1_2634_, lean_object* v_attrName_2635_, lean_object* v_declName_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_){
_start:
{
lean_object* v_res_2642_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(v_00_u03b1_2634_, v_attrName_2635_, v_declName_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_);
v_res_2642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2642_, 0, _res.v0);
}
lean_dec(v___y_2640_);
lean_dec_ref(v___y_2639_);
lean_dec(v___y_2638_);
lean_dec_ref(v___y_2637_);
return v_res_2642_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(lean_object* v_declName_2643_, uint8_t v_s_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_){
_start:
{
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2643_, v_s_2644_, v___y_2646_, v___y_2648_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___boxed(lean_object* v_declName_2652_, lean_object* v_s_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_){
_start:
{
uint8_t v_s_boxed_2659_; lean_object* v_res_2660_; 
v_s_boxed_2659_ = lean_unbox(v_s_2653_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(v_declName_2652_, v_s_boxed_2659_, v___y_2654_, v___y_2655_, v___y_2656_, v___y_2657_);
v_res_2660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2660_, 0, _res.v0);
}
lean_dec(v___y_2657_);
lean_dec_ref(v___y_2656_);
lean_dec(v___y_2655_);
lean_dec_ref(v___y_2654_);
return v_res_2660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7(lean_object* v_00_u03b1_2661_, lean_object* v_ref_2662_, lean_object* v_constName_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_2662_, v_constName_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___boxed(lean_object* v_00_u03b1_2671_, lean_object* v_ref_2672_, lean_object* v_constName_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_){
_start:
{
lean_object* v_res_2679_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7(v_00_u03b1_2671_, v_ref_2672_, v_constName_2673_, v___y_2674_, v___y_2675_, v___y_2676_, v___y_2677_);
v_res_2679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2679_, 0, _res.v0);
}
lean_dec(v___y_2677_);
lean_dec_ref(v___y_2676_);
lean_dec(v___y_2675_);
lean_dec_ref(v___y_2674_);
lean_dec(v_ref_2672_);
return v_res_2679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23(lean_object* v_00_u03b1_2680_, lean_object* v_msg_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_){
_start:
{
return l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___boxed(lean_object* v_00_u03b1_2689_, lean_object* v_msg_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_){
_start:
{
lean_object* v_res_2696_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23(v_00_u03b1_2689_, v_msg_2690_, v___y_2691_, v___y_2692_, v___y_2693_, v___y_2694_);
v_res_2696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2696_, 0, _res.v0);
}
lean_dec(v___y_2694_);
lean_dec_ref(v___y_2693_);
lean_dec(v___y_2692_);
lean_dec_ref(v___y_2691_);
return v_res_2696_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19(lean_object* v_00_u03b1_2697_, lean_object* v_ref_2698_, lean_object* v_msg_2699_, lean_object* v_declHint_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_2698_, v_msg_2699_, v_declHint_2700_, v___y_2701_, v___y_2702_, v___y_2703_, v___y_2704_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___boxed(lean_object* v_00_u03b1_2708_, lean_object* v_ref_2709_, lean_object* v_msg_2710_, lean_object* v_declHint_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
lean_object* v_res_2717_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19(v_00_u03b1_2708_, v_ref_2709_, v_msg_2710_, v_declHint_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
v_res_2717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2717_, 0, _res.v0);
}
lean_dec(v___y_2715_);
lean_dec_ref(v___y_2714_);
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec(v_ref_2709_);
return v_res_2717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30(lean_object* v_msg_2718_, lean_object* v_declHint_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_2718_, v_declHint_2719_, v___y_2723_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___boxed(lean_object* v_msg_2727_, lean_object* v_declHint_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_){
_start:
{
lean_object* v_res_2734_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30(v_msg_2727_, v_declHint_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_);
v_res_2734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2734_, 0, _res.v0);
}
lean_dec(v___y_2732_);
lean_dec_ref(v___y_2731_);
lean_dec(v___y_2730_);
lean_dec_ref(v___y_2729_);
return v_res_2734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26(lean_object* v_00_u03b1_2735_, lean_object* v_ref_2736_, lean_object* v_msg_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_2736_, v_msg_2737_, v___y_2738_, v___y_2739_, v___y_2740_, v___y_2741_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___boxed(lean_object* v_00_u03b1_2745_, lean_object* v_ref_2746_, lean_object* v_msg_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_){
_start:
{
lean_object* v_res_2753_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26(v_00_u03b1_2745_, v_ref_2746_, v_msg_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_);
v_res_2753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2753_, 0, _res.v0);
}
lean_dec(v___y_2751_);
lean_dec_ref(v___y_2750_);
lean_dec(v___y_2749_);
lean_dec_ref(v___y_2748_);
lean_dec(v_ref_2746_);
return v_res_2753_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(lean_object* v_e_2754_, lean_object* v___y_2755_){
_start:
{
uint8_t v___x_2757_; 
v___x_2757_ = l_Lean_Expr_hasMVar(v_e_2754_);
if (v___x_2757_ == 0)
{
uint8_t v_tag_2758_; 
v_tag_2758_ = 0;
struct lean_results_1 _res = {v_e_2754_, v_tag_2758_};
return _res;
}
else
{
lean_object* v___x_2759_; lean_object* v_mctx_2760_; lean_object* v___x_2761_; lean_object* v_fst_2762_; lean_object* v_snd_2763_; lean_object* v___x_2764_; lean_object* v_cache_2765_; lean_object* v_zetaDeltaFVarIds_2766_; lean_object* v_postponed_2767_; lean_object* v_diag_2768_; lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2777_; 
v___x_2759_ = lean_st_ref_get(v___y_2755_);
v_mctx_2760_ = lean_ctor_get(v___x_2759_, 0);
lean_inc_ref(v_mctx_2760_);
lean_dec(v___x_2759_);
v___x_2761_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2754_, v_mctx_2760_);
v_fst_2762_ = lean_ctor_get(v___x_2761_, 0);
lean_inc(v_fst_2762_);
v_snd_2763_ = lean_ctor_get(v___x_2761_, 1);
lean_inc(v_snd_2763_);
lean_dec_ref(v___x_2761_);
v___x_2764_ = lean_st_ref_take(v___y_2755_);
v_cache_2765_ = lean_ctor_get(v___x_2764_, 1);
v_zetaDeltaFVarIds_2766_ = lean_ctor_get(v___x_2764_, 2);
v_postponed_2767_ = lean_ctor_get(v___x_2764_, 3);
v_diag_2768_ = lean_ctor_get(v___x_2764_, 4);
v_isSharedCheck_2777_ = !lean_is_exclusive(v___x_2764_);
if (v_isSharedCheck_2777_ == 0)
{
lean_object* v_unused_2778_; 
v_unused_2778_ = lean_ctor_get(v___x_2764_, 0);
lean_dec(v_unused_2778_);
v___x_2770_ = v___x_2764_;
v_isShared_2771_ = v_isSharedCheck_2777_;
goto v_resetjp_2769_;
}
else
{
lean_inc(v_diag_2768_);
lean_inc(v_postponed_2767_);
lean_inc(v_zetaDeltaFVarIds_2766_);
lean_inc(v_cache_2765_);
lean_dec(v___x_2764_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2777_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
lean_object* v___x_2773_; 
if (v_isShared_2771_ == 0)
{
lean_ctor_set(v___x_2770_, 0, v_snd_2763_);
v___x_2773_ = v___x_2770_;
goto v_reusejp_2772_;
}
else
{
lean_object* v_reuseFailAlloc_2776_; 
v_reuseFailAlloc_2776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2776_, 0, v_snd_2763_);
lean_ctor_set(v_reuseFailAlloc_2776_, 1, v_cache_2765_);
lean_ctor_set(v_reuseFailAlloc_2776_, 2, v_zetaDeltaFVarIds_2766_);
lean_ctor_set(v_reuseFailAlloc_2776_, 3, v_postponed_2767_);
lean_ctor_set(v_reuseFailAlloc_2776_, 4, v_diag_2768_);
v___x_2773_ = v_reuseFailAlloc_2776_;
goto v_reusejp_2772_;
}
v_reusejp_2772_:
{
lean_object* v___x_2774_; uint8_t v_tag_2775_; 
v___x_2774_ = lean_st_ref_put(v___y_2755_, v___x_2773_);
v_tag_2775_ = 0;
struct lean_results_1 _res = {v_fst_2762_, v_tag_2775_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg___boxed(lean_object* v_e_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_){
_start:
{
lean_object* v_res_2782_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_e_2779_, v___y_2780_);
v_res_2782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2782_, 0, _res.v0);
}
lean_dec(v___y_2780_);
return v_res_2782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(lean_object* v_e_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_e_2783_, v___y_2785_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___boxed(lean_object* v_e_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_){
_start:
{
lean_object* v_res_2797_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(v_e_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_);
v_res_2797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2797_, 0, _res.v0);
}
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec(v___y_2793_);
lean_dec_ref(v___y_2792_);
return v_res_2797_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__0(lean_object* v_motive_2798_, lean_object* v___x_2799_, lean_object* v_newEqs1_2800_, uint8_t v___x_2801_, uint8_t v___x_2802_, uint8_t v___x_2803_, lean_object* v_ism1_x27_2804_, lean_object* v_ism2_x27_2805_, lean_object* v_newRefls1_2806_, lean_object* v_newEqs2_2807_, lean_object* v_newRefls2_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___y_2816_; uint8_t v___y_2817_; 
v___x_2814_ = l_Lean_mkAppN(v_motive_2798_, v___x_2799_);
v___x_2815_ = l_Array_append___redArg(v_newEqs1_2800_, v_newEqs2_2807_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2815_, v___x_2814_, v___x_2801_, v___x_2802_, v___x_2802_, v___x_2803_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_);
v___y_2816_ = _res.v0;
v___y_2817_ = _res.v1;
}
lean_dec_ref(v___x_2815_);
if (v___y_2817_ == 0)
{
lean_object* v___x_2818_; lean_object* v___y_2819_; uint8_t v___y_2820_; 
v___x_2818_ = l_Array_append___redArg(v_ism1_x27_2804_, v_ism2_x27_2805_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2818_, v___y_2816_, v___x_2801_, v___x_2802_, v___x_2801_, v___x_2802_, v___x_2803_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_);
v___y_2819_ = _res.v0;
v___y_2820_ = _res.v1;
}
lean_dec_ref(v___x_2818_);
if (v___y_2820_ == 0)
{
lean_object* v___x_2821_; lean_object* v___x_2822_; uint8_t v_tag_2823_; 
v___x_2821_ = l_Array_append___redArg(v_newRefls1_2806_, v_newRefls2_2808_);
v___x_2822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2822_, 0, v___y_2819_);
lean_ctor_set(v___x_2822_, 1, v___x_2821_);
v_tag_2823_ = 0;
struct lean_results_1 _res = {v___x_2822_, v_tag_2823_};
return _res;
}
else
{
uint8_t v_tag_2824_; 
lean_dec_ref(v_newRefls1_2806_);
v_tag_2824_ = 1;
struct lean_results_1 _res = {v___y_2819_, v_tag_2824_};
return _res;
}
}
else
{
uint8_t v_tag_2825_; 
lean_dec_ref(v_newRefls1_2806_);
lean_dec_ref(v_ism1_x27_2804_);
v_tag_2825_ = 1;
struct lean_results_1 _res = {v___y_2816_, v_tag_2825_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0___boxed(lean_object* v_motive_2826_, lean_object* v___x_2827_, lean_object* v_newEqs1_2828_, lean_object* v___x_2829_, lean_object* v___x_2830_, lean_object* v___x_2831_, lean_object* v_ism1_x27_2832_, lean_object* v_ism2_x27_2833_, lean_object* v_newRefls1_2834_, lean_object* v_newEqs2_2835_, lean_object* v_newRefls2_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_){
_start:
{
uint8_t v___x_14260__boxed_2842_; uint8_t v___x_14261__boxed_2843_; uint8_t v___x_14262__boxed_2844_; lean_object* v_res_2845_; 
v___x_14260__boxed_2842_ = lean_unbox(v___x_2829_);
v___x_14261__boxed_2843_ = lean_unbox(v___x_2830_);
v___x_14262__boxed_2844_ = lean_unbox(v___x_2831_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__0(v_motive_2826_, v___x_2827_, v_newEqs1_2828_, v___x_14260__boxed_2842_, v___x_14261__boxed_2843_, v___x_14262__boxed_2844_, v_ism1_x27_2832_, v_ism2_x27_2833_, v_newRefls1_2834_, v_newEqs2_2835_, v_newRefls2_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_);
v_res_2845_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2845_, 0, _res.v0);
}
lean_dec(v___y_2840_);
lean_dec_ref(v___y_2839_);
lean_dec(v___y_2838_);
lean_dec_ref(v___y_2837_);
lean_dec_ref(v_newRefls2_2836_);
lean_dec_ref(v_newEqs2_2835_);
lean_dec_ref(v_ism2_x27_2833_);
lean_dec_ref(v___x_2827_);
return v_res_2845_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__1(lean_object* v_motive_2846_, lean_object* v___x_2847_, uint8_t v___x_2848_, uint8_t v___x_2849_, uint8_t v___x_2850_, lean_object* v_ism1_x27_2851_, lean_object* v_ism2_x27_2852_, lean_object* v_is_2853_, lean_object* v___x_2854_, lean_object* v_newEqs1_2855_, lean_object* v_newRefls1_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_){
_start:
{
lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; lean_object* v___f_2865_; lean_object* v___x_2866_; 
v___x_2862_ = lean_box(v___x_2848_);
v___x_2863_ = lean_box(v___x_2849_);
v___x_2864_ = lean_box(v___x_2850_);
lean_inc_ref(v_ism2_x27_2852_);
v___f_2865_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__0___boxed), 16, 9);
lean_closure_set(v___f_2865_, 0, v_motive_2846_);
lean_closure_set(v___f_2865_, 1, v___x_2847_);
lean_closure_set(v___f_2865_, 2, v_newEqs1_2855_);
lean_closure_set(v___f_2865_, 3, v___x_2862_);
lean_closure_set(v___f_2865_, 4, v___x_2863_);
lean_closure_set(v___f_2865_, 5, v___x_2864_);
lean_closure_set(v___f_2865_, 6, v_ism1_x27_2851_);
lean_closure_set(v___f_2865_, 7, v_ism2_x27_2852_);
lean_closure_set(v___f_2865_, 8, v_newRefls1_2856_);
v___x_2866_ = lean_array_push(v_is_2853_, v___x_2854_);
return l_Lean_Meta_withNewEqs___redArg(v___x_2866_, v_ism2_x27_2852_, v___f_2865_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1___boxed(lean_object* v_motive_2869_, lean_object* v___x_2870_, lean_object* v___x_2871_, lean_object* v___x_2872_, lean_object* v___x_2873_, lean_object* v_ism1_x27_2874_, lean_object* v_ism2_x27_2875_, lean_object* v_is_2876_, lean_object* v___x_2877_, lean_object* v_newEqs1_2878_, lean_object* v_newRefls1_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_){
_start:
{
uint8_t v___x_14313__boxed_2885_; uint8_t v___x_14314__boxed_2886_; uint8_t v___x_14315__boxed_2887_; lean_object* v_res_2888_; 
v___x_14313__boxed_2885_ = lean_unbox(v___x_2871_);
v___x_14314__boxed_2886_ = lean_unbox(v___x_2872_);
v___x_14315__boxed_2887_ = lean_unbox(v___x_2873_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__1(v_motive_2869_, v___x_2870_, v___x_14313__boxed_2885_, v___x_14314__boxed_2886_, v___x_14315__boxed_2887_, v_ism1_x27_2874_, v_ism2_x27_2875_, v_is_2876_, v___x_2877_, v_newEqs1_2878_, v_newRefls1_2879_, v___y_2880_, v___y_2881_, v___y_2882_, v___y_2883_);
v_res_2888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2888_, 0, _res.v0);
}
lean_dec(v___y_2883_);
lean_dec_ref(v___y_2882_);
lean_dec(v___y_2881_);
lean_dec_ref(v___y_2880_);
return v_res_2888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__2(lean_object* v___x_2889_, uint8_t v___x_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
return l_Lean_addDecl(v___x_2889_, v___x_2890_, v___y_2893_, v___y_2894_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2___boxed(lean_object* v___x_2898_, lean_object* v___x_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_){
_start:
{
uint8_t v___x_14359__boxed_2905_; lean_object* v_res_2906_; 
v___x_14359__boxed_2905_ = lean_unbox(v___x_2899_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__2(v___x_2898_, v___x_14359__boxed_2905_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
v_res_2906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2906_, 0, _res.v0);
}
lean_dec(v___y_2903_);
lean_dec_ref(v___y_2902_);
lean_dec(v___y_2901_);
lean_dec_ref(v___y_2900_);
return v_res_2906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(lean_object* v_matcherName_2907_, lean_object* v_info_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_){
_start:
{
lean_object* v___x_2912_; lean_object* v_env_2913_; lean_object* v_nextMacroScope_2914_; lean_object* v_ngen_2915_; lean_object* v_auxDeclNGen_2916_; lean_object* v_traceState_2917_; lean_object* v_recordedDeps_2918_; lean_object* v_messages_2919_; lean_object* v_infoState_2920_; lean_object* v_snapshotTasks_2921_; lean_object* v___x_2923_; uint8_t v_isShared_2924_; uint8_t v_isSharedCheck_2948_; 
v___x_2912_ = lean_st_ref_take(v___y_2910_);
v_env_2913_ = lean_ctor_get(v___x_2912_, 0);
v_nextMacroScope_2914_ = lean_ctor_get(v___x_2912_, 1);
v_ngen_2915_ = lean_ctor_get(v___x_2912_, 2);
v_auxDeclNGen_2916_ = lean_ctor_get(v___x_2912_, 3);
v_traceState_2917_ = lean_ctor_get(v___x_2912_, 4);
v_recordedDeps_2918_ = lean_ctor_get(v___x_2912_, 6);
v_messages_2919_ = lean_ctor_get(v___x_2912_, 7);
v_infoState_2920_ = lean_ctor_get(v___x_2912_, 8);
v_snapshotTasks_2921_ = lean_ctor_get(v___x_2912_, 9);
v_isSharedCheck_2948_ = !lean_is_exclusive(v___x_2912_);
if (v_isSharedCheck_2948_ == 0)
{
lean_object* v_unused_2949_; 
v_unused_2949_ = lean_ctor_get(v___x_2912_, 5);
lean_dec(v_unused_2949_);
v___x_2923_ = v___x_2912_;
v_isShared_2924_ = v_isSharedCheck_2948_;
goto v_resetjp_2922_;
}
else
{
lean_inc(v_snapshotTasks_2921_);
lean_inc(v_infoState_2920_);
lean_inc(v_messages_2919_);
lean_inc(v_recordedDeps_2918_);
lean_inc(v_traceState_2917_);
lean_inc(v_auxDeclNGen_2916_);
lean_inc(v_ngen_2915_);
lean_inc(v_nextMacroScope_2914_);
lean_inc(v_env_2913_);
lean_dec(v___x_2912_);
v___x_2923_ = lean_box(0);
v_isShared_2924_ = v_isSharedCheck_2948_;
goto v_resetjp_2922_;
}
v_resetjp_2922_:
{
lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2928_; 
v___x_2925_ = l_Lean_Meta_Match_Extension_addMatcherInfo(v_env_2913_, v_matcherName_2907_, v_info_2908_);
v___x_2926_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_2924_ == 0)
{
lean_ctor_set(v___x_2923_, 5, v___x_2926_);
lean_ctor_set(v___x_2923_, 0, v___x_2925_);
v___x_2928_ = v___x_2923_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2947_; 
v_reuseFailAlloc_2947_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2947_, 0, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2947_, 1, v_nextMacroScope_2914_);
lean_ctor_set(v_reuseFailAlloc_2947_, 2, v_ngen_2915_);
lean_ctor_set(v_reuseFailAlloc_2947_, 3, v_auxDeclNGen_2916_);
lean_ctor_set(v_reuseFailAlloc_2947_, 4, v_traceState_2917_);
lean_ctor_set(v_reuseFailAlloc_2947_, 5, v___x_2926_);
lean_ctor_set(v_reuseFailAlloc_2947_, 6, v_recordedDeps_2918_);
lean_ctor_set(v_reuseFailAlloc_2947_, 7, v_messages_2919_);
lean_ctor_set(v_reuseFailAlloc_2947_, 8, v_infoState_2920_);
lean_ctor_set(v_reuseFailAlloc_2947_, 9, v_snapshotTasks_2921_);
v___x_2928_ = v_reuseFailAlloc_2947_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v_mctx_2931_; lean_object* v_zetaDeltaFVarIds_2932_; lean_object* v_postponed_2933_; lean_object* v_diag_2934_; lean_object* v___x_2936_; uint8_t v_isShared_2937_; uint8_t v_isSharedCheck_2945_; 
v___x_2929_ = lean_st_ref_put(v___y_2910_, v___x_2928_);
v___x_2930_ = lean_st_ref_take(v___y_2909_);
v_mctx_2931_ = lean_ctor_get(v___x_2930_, 0);
v_zetaDeltaFVarIds_2932_ = lean_ctor_get(v___x_2930_, 2);
v_postponed_2933_ = lean_ctor_get(v___x_2930_, 3);
v_diag_2934_ = lean_ctor_get(v___x_2930_, 4);
v_isSharedCheck_2945_ = !lean_is_exclusive(v___x_2930_);
if (v_isSharedCheck_2945_ == 0)
{
lean_object* v_unused_2946_; 
v_unused_2946_ = lean_ctor_get(v___x_2930_, 1);
lean_dec(v_unused_2946_);
v___x_2936_ = v___x_2930_;
v_isShared_2937_ = v_isSharedCheck_2945_;
goto v_resetjp_2935_;
}
else
{
lean_inc(v_diag_2934_);
lean_inc(v_postponed_2933_);
lean_inc(v_zetaDeltaFVarIds_2932_);
lean_inc(v_mctx_2931_);
lean_dec(v___x_2930_);
v___x_2936_ = lean_box(0);
v_isShared_2937_ = v_isSharedCheck_2945_;
goto v_resetjp_2935_;
}
v_resetjp_2935_:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2941_; 
v___x_2938_ = lean_box(0);
v___x_2939_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2937_ == 0)
{
lean_ctor_set(v___x_2936_, 1, v___x_2939_);
v___x_2941_ = v___x_2936_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2944_; 
v_reuseFailAlloc_2944_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2944_, 0, v_mctx_2931_);
lean_ctor_set(v_reuseFailAlloc_2944_, 1, v___x_2939_);
lean_ctor_set(v_reuseFailAlloc_2944_, 2, v_zetaDeltaFVarIds_2932_);
lean_ctor_set(v_reuseFailAlloc_2944_, 3, v_postponed_2933_);
lean_ctor_set(v_reuseFailAlloc_2944_, 4, v_diag_2934_);
v___x_2941_ = v_reuseFailAlloc_2944_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
lean_object* v___x_2942_; uint8_t v_tag_2943_; 
v___x_2942_ = lean_st_ref_put(v___y_2909_, v___x_2941_);
v_tag_2943_ = 0;
struct lean_results_1 _res = {v___x_2938_, v_tag_2943_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg___boxed(lean_object* v_matcherName_2950_, lean_object* v_info_2951_, lean_object* v___y_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_){
_start:
{
lean_object* v_res_2955_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_matcherName_2950_, v_info_2951_, v___y_2952_, v___y_2953_);
v_res_2955_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2955_, 0, _res.v0);
}
lean_dec(v___y_2953_);
lean_dec(v___y_2952_);
return v_res_2955_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2957_; lean_object* v___x_2958_; 
v___x_2957_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0));
v___x_2958_ = l_Lean_stringToMessageData(v___x_2957_);
return v___x_2958_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2960_; lean_object* v___x_2961_; 
v___x_2960_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2));
v___x_2961_ = l_Lean_stringToMessageData(v___x_2960_);
return v___x_2961_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; 
v___x_2967_ = lean_box(0);
v___x_2968_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6));
v___x_2969_ = l_Lean_mkConst(v___x_2968_, v___x_2967_);
return v___x_2969_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_2971_; lean_object* v___x_2972_; 
v___x_2971_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8));
v___x_2972_ = l_Lean_stringToMessageData(v___x_2971_);
return v___x_2972_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(lean_object* v___x_2973_, lean_object* v_a_2974_, lean_object* v___x_2975_, lean_object* v_zs1_2976_, lean_object* v_snd_2977_, uint8_t v___x_2978_, uint8_t v___x_2979_, uint8_t v___x_2980_, lean_object* v_alts_2981_, lean_object* v_zs2_2982_, lean_object* v___ctorRet2_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_){
_start:
{
lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___y_2991_; uint8_t v___y_2992_; 
v___x_2989_ = lean_array_get_borrowed(v___x_2973_, v_a_2974_, v___x_2975_);
lean_inc_ref(v_zs1_2976_);
v___x_2990_ = l_Array_append___redArg(v_zs1_2976_, v_zs2_2982_);
lean_inc(v___x_2989_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v___x_2989_, v___x_2990_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
v___y_2991_ = _res.v0;
v___y_2992_ = _res.v1;
}
if (v___y_2992_ == 0)
{
lean_object* v___x_2993_; lean_object* v___y_2994_; uint8_t v___y_2995_; 
v___x_2993_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_2991_, v___x_2993_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
v___y_2994_ = _res.v0;
v___y_2995_ = _res.v1;
}
if (v___y_2995_ == 0)
{
lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___x_2999_; lean_object* v___y_3000_; uint8_t v___y_3001_; 
v___x_2996_ = l_Lean_Expr_mvarId_x21(v___y_2994_);
v___x_2997_ = lean_array_get_size(v_snd_2977_);
v___x_2998_ = lean_box(0);
v___x_2999_ = lean_box(0);
lean_inc_ref(v___y_2986_);
{
struct lean_results_1 _res = l_Lean_Meta_Cases_unifyEqs_x3f(v___x_2997_, v___x_2996_, v___x_2998_, v___x_2999_, v___x_2978_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
v___y_3000_ = _res.v0;
v___y_3001_ = _res.v1;
}
if (v___y_3001_ == 0)
{
if (lean_obj_tag(v___y_3000_) == 1)
{
lean_object* v_val_3002_; lean_object* v___x_3004_; uint8_t v_isShared_3005_; uint8_t v_isSharedCheck_3044_; 
v_val_3002_ = lean_ctor_get(v___y_3000_, 0);
v_isSharedCheck_3044_ = !lean_is_exclusive(v___y_3000_);
if (v_isSharedCheck_3044_ == 0)
{
v___x_3004_ = v___y_3000_;
v_isShared_3005_ = v_isSharedCheck_3044_;
goto v_resetjp_3003_;
}
else
{
lean_inc(v_val_3002_);
lean_dec(v___y_3000_);
v___x_3004_ = lean_box(0);
v_isShared_3005_ = v_isSharedCheck_3044_;
goto v_resetjp_3003_;
}
v_resetjp_3003_:
{
lean_object* v_fst_3006_; lean_object* v___x_3008_; uint8_t v_isShared_3009_; uint8_t v_isSharedCheck_3042_; 
v_fst_3006_ = lean_ctor_get(v_val_3002_, 0);
v_isSharedCheck_3042_ = !lean_is_exclusive(v_val_3002_);
if (v_isSharedCheck_3042_ == 0)
{
lean_object* v_unused_3043_; 
v_unused_3043_ = lean_ctor_get(v_val_3002_, 1);
lean_dec(v_unused_3043_);
v___x_3008_ = v_val_3002_;
v_isShared_3009_ = v_isSharedCheck_3042_;
goto v_resetjp_3007_;
}
else
{
lean_inc(v_fst_3006_);
lean_dec(v_val_3002_);
v___x_3008_ = lean_box(0);
v_isShared_3009_ = v_isSharedCheck_3042_;
goto v_resetjp_3007_;
}
v_resetjp_3007_:
{
lean_object* v___y_3011_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; uint8_t v___x_3037_; 
v___x_3034_ = lean_array_get_borrowed(v___x_2973_, v_alts_2981_, v___x_2975_);
v___x_3035_ = lean_array_get_size(v_zs1_2976_);
lean_dec_ref(v_zs1_2976_);
v___x_3036_ = lean_unsigned_to_nat(0u);
v___x_3037_ = lean_nat_dec_eq(v___x_3035_, v___x_3036_);
if (v___x_3037_ == 0)
{
lean_inc(v___x_3034_);
v___y_3011_ = v___x_3034_;
goto v___jp_3010_;
}
else
{
lean_object* v___x_3038_; uint8_t v___x_3039_; 
v___x_3038_ = lean_array_get_size(v_zs2_2982_);
v___x_3039_ = lean_nat_dec_eq(v___x_3038_, v___x_3036_);
if (v___x_3039_ == 0)
{
lean_inc(v___x_3034_);
v___y_3011_ = v___x_3034_;
goto v___jp_3010_;
}
else
{
lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3040_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7);
lean_inc(v___x_3034_);
v___x_3041_ = l_Lean_Expr_app___override(v___x_3034_, v___x_3040_);
v___y_3011_ = v___x_3041_;
goto v___jp_3010_;
}
}
v___jp_3010_:
{
uint8_t v___x_3012_; lean_object* v___x_3013_; lean_object* v___y_3014_; uint8_t v___y_3015_; 
v___x_3012_ = 0;
v___x_3013_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3013_, 0, v___x_3012_);
lean_ctor_set_uint8(v___x_3013_, 1, v___x_2979_);
lean_ctor_set_uint8(v___x_3013_, 2, v___x_2978_);
lean_ctor_set_uint8(v___x_3013_, 3, v___x_2979_);
lean_inc_ref(v___y_3011_);
lean_inc(v_fst_3006_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_fst_3006_, v___y_3011_, v___x_3013_, v___x_2999_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
v___y_3014_ = _res.v0;
v___y_3015_ = _res.v1;
}
if (v___y_3015_ == 0)
{
if (lean_obj_tag(v___y_3014_) == 0)
{
lean_object* v___y_3016_; uint8_t v___y_3017_; 
lean_dec_ref(v___y_3011_);
lean_del_object(v___x_3008_);
lean_dec(v_fst_3006_);
lean_del_object(v___x_3004_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v___y_2994_, v___y_2985_);
v___y_3016_ = _res.v0;
v___y_3017_ = _res.v1;
}
if (v___y_3017_ == 0)
{
lean_object* v___y_3018_; uint8_t v___y_3019_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2990_, v___y_3016_, v___x_2978_, v___x_2979_, v___x_2978_, v___x_2979_, v___x_2980_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
v___y_3018_ = _res.v0;
v___y_3019_ = _res.v1;
}
lean_dec_ref(v___x_2990_);
struct lean_results_1 _res = {v___y_3018_, v___y_3019_};
return _res;
}
else
{
lean_dec_ref(v___x_2990_);
struct lean_results_1 _res = {v___y_3016_, v___y_3017_};
return _res;
}
}
else
{
lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3023_; 
lean_dec(v___y_3014_);
lean_dec(v___y_2994_);
lean_dec_ref(v___x_2990_);
v___x_3020_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1);
v___x_3021_ = l_Lean_MessageData_ofExpr(v___y_3011_);
if (v_isShared_3009_ == 0)
{
lean_ctor_set_tag(v___x_3008_, 8);
lean_ctor_set(v___x_3008_, 1, v___x_3021_);
lean_ctor_set(v___x_3008_, 0, v___x_3020_);
v___x_3023_ = v___x_3008_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v___x_3020_);
lean_ctor_set(v_reuseFailAlloc_3032_, 1, v___x_3021_);
v___x_3023_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3027_; 
v___x_3024_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3);
v___x_3025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3025_, 0, v___x_3023_);
lean_ctor_set(v___x_3025_, 1, v___x_3024_);
if (v_isShared_3005_ == 0)
{
lean_ctor_set_tag(v___x_3004_, 2);
lean_ctor_set(v___x_3004_, 0, v_fst_3006_);
v___x_3027_ = v___x_3004_;
goto v_reusejp_3026_;
}
else
{
lean_object* v_reuseFailAlloc_3031_; 
v_reuseFailAlloc_3031_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3031_, 0, v_fst_3006_);
v___x_3027_ = v_reuseFailAlloc_3031_;
goto v_reusejp_3026_;
}
v_reusejp_3026_:
{
lean_object* v___x_3028_; 
v___x_3028_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3028_, 0, v___x_3025_);
lean_ctor_set(v___x_3028_, 1, v___x_3027_);
return l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_3028_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
}
}
}
}
else
{
uint8_t v_tag_3033_; 
lean_dec_ref(v___y_3011_);
lean_del_object(v___x_3008_);
lean_dec(v_fst_3006_);
lean_del_object(v___x_3004_);
lean_dec(v___y_2994_);
lean_dec_ref(v___x_2990_);
v_tag_3033_ = 1;
struct lean_results_1 _res = {v___y_3014_, v_tag_3033_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3045_; 
lean_dec(v___y_3000_);
lean_dec(v___y_2994_);
lean_dec_ref(v___x_2990_);
lean_dec_ref(v_zs1_2976_);
v___x_3045_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9);
return l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_3045_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
}
}
else
{
uint8_t v_tag_3048_; 
lean_dec(v___y_2994_);
lean_dec_ref(v___x_2990_);
lean_dec_ref(v_zs1_2976_);
v_tag_3048_ = 1;
struct lean_results_1 _res = {v___y_3000_, v_tag_3048_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2990_);
lean_dec_ref(v_zs1_2976_);
struct lean_results_1 _res = {v___y_2994_, v___y_2995_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2990_);
lean_dec_ref(v_zs1_2976_);
struct lean_results_1 _res = {v___y_2991_, v___y_2992_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed(lean_object* v___x_3049_, lean_object* v_a_3050_, lean_object* v___x_3051_, lean_object* v_zs1_3052_, lean_object* v_snd_3053_, lean_object* v___x_3054_, lean_object* v___x_3055_, lean_object* v___x_3056_, lean_object* v_alts_3057_, lean_object* v_zs2_3058_, lean_object* v___ctorRet2_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_){
_start:
{
uint8_t v___x_14535__boxed_3065_; uint8_t v___x_14536__boxed_3066_; uint8_t v___x_14537__boxed_3067_; lean_object* v_res_3068_; 
v___x_14535__boxed_3065_ = lean_unbox(v___x_3054_);
v___x_14536__boxed_3066_ = lean_unbox(v___x_3055_);
v___x_14537__boxed_3067_ = lean_unbox(v___x_3056_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(v___x_3049_, v_a_3050_, v___x_3051_, v_zs1_3052_, v_snd_3053_, v___x_14535__boxed_3065_, v___x_14536__boxed_3066_, v___x_14537__boxed_3067_, v_alts_3057_, v_zs2_3058_, v___ctorRet2_3059_, v___y_3060_, v___y_3061_, v___y_3062_, v___y_3063_);
v_res_3068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3068_, 0, _res.v0);
}
lean_dec(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v___y_3061_);
lean_dec_ref(v___y_3060_);
lean_dec_ref(v___ctorRet2_3059_);
lean_dec_ref(v_zs2_3058_);
lean_dec_ref(v_alts_3057_);
lean_dec_ref(v_snd_3053_);
lean_dec(v___x_3051_);
lean_dec_ref(v_a_3050_);
lean_dec_ref(v___x_3049_);
return v_res_3068_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(lean_object* v___x_3069_, lean_object* v_a_3070_, lean_object* v___x_3071_, lean_object* v_snd_3072_, uint8_t v___x_3073_, uint8_t v___x_3074_, uint8_t v___x_3075_, lean_object* v_alts_3076_, lean_object* v_a_3077_, lean_object* v_zs1_3078_, lean_object* v___ctorRet1_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_){
_start:
{
lean_object* v___x_3085_; lean_object* v___x_3086_; lean_object* v___x_3087_; lean_object* v___f_3088_; 
v___x_3085_ = lean_box(v___x_3073_);
v___x_3086_ = lean_box(v___x_3074_);
v___x_3087_ = lean_box(v___x_3075_);
v___f_3088_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed), 16, 9);
lean_closure_set(v___f_3088_, 0, v___x_3069_);
lean_closure_set(v___f_3088_, 1, v_a_3070_);
lean_closure_set(v___f_3088_, 2, v___x_3071_);
lean_closure_set(v___f_3088_, 3, v_zs1_3078_);
lean_closure_set(v___f_3088_, 4, v_snd_3072_);
lean_closure_set(v___f_3088_, 5, v___x_3085_);
lean_closure_set(v___f_3088_, 6, v___x_3086_);
lean_closure_set(v___f_3088_, 7, v___x_3087_);
lean_closure_set(v___f_3088_, 8, v_alts_3076_);
return l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_3077_, v___f_3088_, v___x_3073_, v___y_3080_, v___y_3081_, v___y_3082_, v___y_3083_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed(lean_object* v___x_3091_, lean_object* v_a_3092_, lean_object* v___x_3093_, lean_object* v_snd_3094_, lean_object* v___x_3095_, lean_object* v___x_3096_, lean_object* v___x_3097_, lean_object* v_alts_3098_, lean_object* v_a_3099_, lean_object* v_zs1_3100_, lean_object* v___ctorRet1_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_){
_start:
{
uint8_t v___x_14711__boxed_3107_; uint8_t v___x_14712__boxed_3108_; uint8_t v___x_14713__boxed_3109_; lean_object* v_res_3110_; 
v___x_14711__boxed_3107_ = lean_unbox(v___x_3095_);
v___x_14712__boxed_3108_ = lean_unbox(v___x_3096_);
v___x_14713__boxed_3109_ = lean_unbox(v___x_3097_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(v___x_3091_, v_a_3092_, v___x_3093_, v_snd_3094_, v___x_14711__boxed_3107_, v___x_14712__boxed_3108_, v___x_14713__boxed_3109_, v_alts_3098_, v_a_3099_, v_zs1_3100_, v___ctorRet1_3101_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_);
v_res_3110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3110_, 0, _res.v0);
}
lean_dec(v___y_3105_);
lean_dec_ref(v___y_3104_);
lean_dec(v___y_3103_);
lean_dec_ref(v___y_3102_);
lean_dec_ref(v___ctorRet1_3101_);
return v_res_3110_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(lean_object* v_tail_3111_, lean_object* v_params_3112_, lean_object* v_a_3113_, lean_object* v_snd_3114_, lean_object* v_alts_3115_, size_t v_sz_3116_, size_t v_i_3117_, lean_object* v_bs_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_){
_start:
{
uint8_t v___x_3124_; 
v___x_3124_ = lean_usize_dec_lt(v_i_3117_, v_sz_3116_);
if (v___x_3124_ == 0)
{
uint8_t v_tag_3125_; 
lean_dec_ref(v_alts_3115_);
lean_dec_ref(v_snd_3114_);
lean_dec_ref(v_a_3113_);
lean_dec(v_tail_3111_);
v_tag_3125_ = 0;
struct lean_results_1 _res = {v_bs_3118_, v_tag_3125_};
return _res;
}
else
{
lean_object* v___x_3126_; uint8_t v___x_3127_; uint8_t v___x_3128_; lean_object* v_v_3129_; lean_object* v___x_3130_; lean_object* v_bs_x27_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; 
v___x_3126_ = l_Lean_instInhabitedExpr;
v___x_3127_ = 0;
v___x_3128_ = 1;
v_v_3129_ = lean_array_uget(v_bs_3118_, v_i_3117_);
v___x_3130_ = lean_unsigned_to_nat(0u);
v_bs_x27_3131_ = lean_array_uset(v_bs_3118_, v_i_3117_, v___x_3130_);
v___x_3132_ = lean_usize_to_nat(v_i_3117_);
lean_inc(v_tail_3111_);
v___x_3133_ = l_Lean_mkConst(v_v_3129_, v_tail_3111_);
v___x_3134_ = l_Lean_mkAppN(v___x_3133_, v_params_3112_);
v___x_3135_ = lean_infer_type(v___x_3134_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_);
if (lean_ptr_tag(v___x_3135_) == 0)
{
lean_object* v_a_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___f_3140_; lean_object* v___y_3141_; uint8_t v___y_3142_; 
v_a_3136_ = lean_ctor_get(v___x_3135_, 0);
lean_inc_n(v_a_3136_, 2);
lean_dec_ref_known(v___x_3135_, 1);
v___x_3137_ = lean_box(v___x_3127_);
v___x_3138_ = lean_box(v___x_3124_);
v___x_3139_ = lean_box(v___x_3128_);
lean_inc_ref(v_alts_3115_);
lean_inc_ref(v_snd_3114_);
lean_inc_ref(v_a_3113_);
v___f_3140_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3140_, 0, v___x_3126_);
lean_closure_set(v___f_3140_, 1, v_a_3113_);
lean_closure_set(v___f_3140_, 2, v___x_3132_);
lean_closure_set(v___f_3140_, 3, v_snd_3114_);
lean_closure_set(v___f_3140_, 4, v___x_3137_);
lean_closure_set(v___f_3140_, 5, v___x_3138_);
lean_closure_set(v___f_3140_, 6, v___x_3139_);
lean_closure_set(v___f_3140_, 7, v_alts_3115_);
lean_closure_set(v___f_3140_, 8, v_a_3136_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_3136_, v___f_3140_, v___x_3127_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_);
v___y_3141_ = _res.v0;
v___y_3142_ = _res.v1;
}
if (v___y_3142_ == 0)
{
size_t v___x_3143_; size_t v___x_3144_; lean_object* v___x_3145_; 
v___x_3143_ = ((size_t)1ULL);
v___x_3144_ = lean_usize_add(v_i_3117_, v___x_3143_);
v___x_3145_ = lean_array_uset(v_bs_x27_3131_, v_i_3117_, v___y_3141_);
v_i_3117_ = v___x_3144_;
v_bs_3118_ = v___x_3145_;
goto _start;
}
else
{
uint8_t v_tag_3148_; 
lean_dec_ref(v_bs_x27_3131_);
lean_dec_ref(v_alts_3115_);
lean_dec_ref(v_snd_3114_);
lean_dec_ref(v_a_3113_);
lean_dec(v_tail_3111_);
v_tag_3148_ = 1;
struct lean_results_1 _res = {v___y_3141_, v_tag_3148_};
return _res;
}
}
else
{
lean_object* v_a_3149_; uint8_t v_tag_3150_; 
lean_dec(v___x_3132_);
lean_dec_ref(v_bs_x27_3131_);
lean_dec_ref(v_alts_3115_);
lean_dec_ref(v_snd_3114_);
lean_dec_ref(v_a_3113_);
lean_dec(v_tail_3111_);
v_a_3149_ = lean_ctor_get(v___x_3135_, 0);
lean_inc(v_a_3149_);
lean_dec_ref_known(v___x_3135_, 1);
v_tag_3150_ = 1;
struct lean_results_1 _res = {v_a_3149_, v_tag_3150_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___boxed(lean_object* v_tail_3151_, lean_object* v_params_3152_, lean_object* v_a_3153_, lean_object* v_snd_3154_, lean_object* v_alts_3155_, lean_object* v_sz_3156_, lean_object* v_i_3157_, lean_object* v_bs_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_){
_start:
{
size_t v_sz_boxed_3164_; size_t v_i_boxed_3165_; lean_object* v_res_3166_; 
v_sz_boxed_3164_ = lean_unbox_usize(v_sz_3156_);
lean_dec(v_sz_3156_);
v_i_boxed_3165_ = lean_unbox_usize(v_i_3157_);
lean_dec(v_i_3157_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_3151_, v_params_3152_, v_a_3153_, v_snd_3154_, v_alts_3155_, v_sz_boxed_3164_, v_i_boxed_3165_, v_bs_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_);
v_res_3166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3166_, 0, _res.v0);
}
lean_dec(v___y_3162_);
lean_dec_ref(v___y_3161_);
lean_dec(v___y_3160_);
lean_dec_ref(v___y_3159_);
lean_dec_ref(v_params_3152_);
return v_res_3166_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___lam__3___closed__0(void){
_start:
{
lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; 
v___x_3167_ = lean_box(0);
v___x_3168_ = lean_unsigned_to_nat(16u);
v___x_3169_ = lean_mk_array(v___x_3168_, v___x_3167_);
return v___x_3169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__3(lean_object* v_motive_3170_, lean_object* v___x_3171_, uint8_t v___x_3172_, uint8_t v___x_3173_, uint8_t v___x_3174_, lean_object* v_ism1_x27_3175_, lean_object* v_is_3176_, lean_object* v___x_3177_, lean_object* v___x_3178_, lean_object* v___x_3179_, lean_object* v___x_3180_, lean_object* v_params_3181_, lean_object* v___x_3182_, lean_object* v___x_3183_, lean_object* v_heq_3184_, lean_object* v_val_3185_, lean_object* v_tail_3186_, lean_object* v_alts_3187_, size_t v_sz_3188_, size_t v___x_3189_, lean_object* v___x_3190_, lean_object* v___x_3191_, lean_object* v_declName_3192_, lean_object* v_levelParams_3193_, lean_object* v_numIndices_3194_, lean_object* v___x_3195_, lean_object* v___x_3196_, lean_object* v_numParams_3197_, lean_object* v_snd_3198_, lean_object* v_ism2_x27_3199_, lean_object* v_x_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_){
_start:
{
lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; lean_object* v___f_3209_; lean_object* v___x_3210_; lean_object* v___y_3211_; uint8_t v___y_3212_; 
v___x_3206_ = lean_box(v___x_3172_);
v___x_3207_ = lean_box(v___x_3173_);
v___x_3208_ = lean_box(v___x_3174_);
lean_inc_ref(v___x_3177_);
lean_inc_ref_n(v_is_3176_, 2);
lean_inc_ref(v_ism1_x27_3175_);
lean_inc_ref(v_motive_3170_);
v___f_3209_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3209_, 0, v_motive_3170_);
lean_closure_set(v___f_3209_, 1, v___x_3171_);
lean_closure_set(v___f_3209_, 2, v___x_3206_);
lean_closure_set(v___f_3209_, 3, v___x_3207_);
lean_closure_set(v___f_3209_, 4, v___x_3208_);
lean_closure_set(v___f_3209_, 5, v_ism1_x27_3175_);
lean_closure_set(v___f_3209_, 6, v_ism2_x27_3199_);
lean_closure_set(v___f_3209_, 7, v_is_3176_);
lean_closure_set(v___f_3209_, 8, v___x_3177_);
lean_inc_ref(v___x_3178_);
v___x_3210_ = lean_array_push(v_is_3176_, v___x_3178_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewEqs___redArg(v___x_3210_, v_ism1_x27_3175_, v___f_3209_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
v___y_3211_ = _res.v0;
v___y_3212_ = _res.v1;
}
if (v___y_3212_ == 0)
{
lean_object* v_fst_3213_; lean_object* v_snd_3214_; lean_object* v___x_3216_; uint8_t v_isShared_3217_; uint8_t v_isSharedCheck_3291_; 
v_fst_3213_ = lean_ctor_get(v___y_3211_, 0);
v_snd_3214_ = lean_ctor_get(v___y_3211_, 1);
v_isSharedCheck_3291_ = !lean_is_exclusive(v___y_3211_);
if (v_isSharedCheck_3291_ == 0)
{
v___x_3216_ = v___y_3211_;
v_isShared_3217_ = v_isSharedCheck_3291_;
goto v_resetjp_3215_;
}
else
{
lean_inc(v_snd_3214_);
lean_inc(v_fst_3213_);
lean_dec(v___y_3211_);
v___x_3216_ = lean_box(0);
v_isShared_3217_ = v_isSharedCheck_3291_;
goto v_resetjp_3215_;
}
v_resetjp_3215_:
{
lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___y_3227_; uint8_t v___y_3228_; 
v___x_3218_ = l_Lean_mkConst(v___x_3179_, v___x_3180_);
v___x_3219_ = l_Lean_mkAppN(v___x_3218_, v_params_3181_);
v___x_3220_ = l_Lean_Expr_app___override(v___x_3219_, v_fst_3213_);
lean_inc_ref(v_is_3176_);
v___x_3221_ = l_Array_append___redArg(v_is_3176_, v___x_3182_);
v___x_3222_ = l_Array_append___redArg(v___x_3221_, v_is_3176_);
v___x_3223_ = l_Array_append___redArg(v___x_3222_, v___x_3183_);
v___x_3224_ = l_Lean_mkAppN(v___x_3220_, v___x_3223_);
lean_dec_ref(v___x_3223_);
lean_inc_ref(v_heq_3184_);
v___x_3225_ = l_Lean_Expr_app___override(v___x_3224_, v_heq_3184_);
v___x_3226_ = l_Lean_InductiveVal_numCtors(v_val_3185_);
lean_inc_ref(v___x_3225_);
{
struct lean_results_1 _res = l_Lean_Meta_inferArgumentTypesN(v___x_3226_, v___x_3225_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
v___y_3227_ = _res.v0;
v___y_3228_ = _res.v1;
}
if (v___y_3228_ == 0)
{
lean_object* v___y_3229_; uint8_t v___y_3230_; 
lean_inc_ref(v_alts_3187_);
lean_inc(v_snd_3214_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_3186_, v_params_3181_, v___y_3227_, v_snd_3214_, v_alts_3187_, v_sz_3188_, v___x_3189_, v___x_3190_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
v___y_3229_ = _res.v0;
v___y_3230_ = _res.v1;
}
if (v___y_3230_ == 0)
{
lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___y_3244_; uint8_t v___y_3245_; 
v___x_3231_ = l_Lean_mkAppN(v___x_3225_, v___y_3229_);
lean_dec(v___y_3229_);
v___x_3232_ = l_Lean_mkAppN(v___x_3231_, v_snd_3214_);
lean_dec(v_snd_3214_);
lean_inc_ref(v___x_3191_);
v___x_3233_ = lean_array_push(v___x_3191_, v_motive_3170_);
v___x_3234_ = l_Array_append___redArg(v_params_3181_, v___x_3233_);
lean_dec_ref(v___x_3233_);
v___x_3235_ = l_Array_append___redArg(v___x_3234_, v_is_3176_);
lean_dec_ref(v_is_3176_);
v___x_3236_ = lean_unsigned_to_nat(2u);
v___x_3237_ = lean_mk_empty_array_with_capacity(v___x_3236_);
v___x_3238_ = lean_array_push(v___x_3237_, v___x_3178_);
v___x_3239_ = lean_array_push(v___x_3238_, v___x_3177_);
v___x_3240_ = l_Array_append___redArg(v___x_3235_, v___x_3239_);
lean_dec_ref(v___x_3239_);
v___x_3241_ = lean_array_push(v___x_3191_, v_heq_3184_);
v___x_3242_ = l_Array_append___redArg(v___x_3240_, v___x_3241_);
lean_dec_ref(v___x_3241_);
v___x_3243_ = l_Array_append___redArg(v___x_3242_, v_alts_3187_);
lean_dec_ref(v_alts_3187_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3243_, v___x_3232_, v___x_3172_, v___x_3173_, v___x_3172_, v___x_3173_, v___x_3174_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
v___y_3244_ = _res.v0;
v___y_3245_ = _res.v1;
}
lean_dec_ref(v___x_3243_);
if (v___y_3245_ == 0)
{
lean_object* v___x_3246_; 
lean_inc(v___y_3244_);
v___x_3246_ = lean_infer_type(v___y_3244_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
if (lean_ptr_tag(v___x_3246_) == 0)
{
lean_object* v_a_3247_; lean_object* v___x_3249_; uint8_t v_isShared_3250_; uint8_t v_isSharedCheck_3285_; 
v_a_3247_ = lean_ctor_get(v___x_3246_, 0);
v_isSharedCheck_3285_ = !lean_is_exclusive(v___x_3246_);
if (v_isSharedCheck_3285_ == 0)
{
v___x_3249_ = v___x_3246_;
v_isShared_3250_ = v_isSharedCheck_3285_;
goto v_resetjp_3248_;
}
else
{
lean_inc(v_a_3247_);
lean_dec(v___x_3246_);
v___x_3249_ = lean_box(0);
v_isShared_3250_ = v_isSharedCheck_3285_;
goto v_resetjp_3248_;
}
v_resetjp_3248_:
{
lean_object* v___x_3251_; lean_object* v___y_3252_; uint8_t v___y_3253_; lean_object* v___x_3255_; 
v___x_3251_ = lean_box(1);
lean_inc(v_declName_3192_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_declName_3192_, v_levelParams_3193_, v_a_3247_, v___y_3244_, v___x_3251_, v___y_3204_);
v___y_3252_ = _res.v0;
v___y_3253_ = _res.v1;
}
if (v_isShared_3250_ == 0)
{
lean_ctor_set_tag(v___x_3249_, 1);
lean_ctor_set(v___x_3249_, 0, v___y_3252_);
v___x_3255_ = v___x_3249_;
goto v_reusejp_3254_;
}
else
{
lean_object* v_reuseFailAlloc_3284_; 
v_reuseFailAlloc_3284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3284_, 0, v___y_3252_);
v___x_3255_ = v_reuseFailAlloc_3284_;
goto v_reusejp_3254_;
}
v_reusejp_3254_:
{
lean_object* v___x_3256_; lean_object* v___f_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3264_; 
v___x_3256_ = lean_box(v___x_3172_);
lean_inc_ref(v___x_3255_);
v___f_3257_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__2___boxed), 7, 2);
lean_closure_set(v___f_3257_, 0, v___x_3255_);
lean_closure_set(v___f_3257_, 1, v___x_3256_);
v___x_3258_ = lean_nat_add(v_numIndices_3194_, v___x_3195_);
lean_inc(v___x_3196_);
v___x_3259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3259_, 0, v___x_3196_);
v___x_3260_ = lean_box(0);
lean_inc(v___x_3258_);
v___x_3261_ = lean_mk_array(v___x_3258_, v___x_3260_);
v___x_3262_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___lam__3___closed__0, &l_Lean_mkCasesOnSameCtor___lam__3___closed__0_once, _init_l_Lean_mkCasesOnSameCtor___lam__3___closed__0);
if (v_isShared_3217_ == 0)
{
lean_ctor_set(v___x_3216_, 1, v___x_3262_);
lean_ctor_set(v___x_3216_, 0, v___x_3196_);
v___x_3264_ = v___x_3216_;
goto v_reusejp_3263_;
}
else
{
lean_object* v_reuseFailAlloc_3283_; 
v_reuseFailAlloc_3283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3283_, 0, v___x_3196_);
lean_ctor_set(v_reuseFailAlloc_3283_, 1, v___x_3262_);
v___x_3264_ = v_reuseFailAlloc_3283_;
goto v_reusejp_3263_;
}
v_reusejp_3263_:
{
lean_object* v___x_3265_; uint8_t v___y_3267_; uint8_t v___x_3282_; 
v___x_3265_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3265_, 0, v_numParams_3197_);
lean_ctor_set(v___x_3265_, 1, v___x_3258_);
lean_ctor_set(v___x_3265_, 2, v_snd_3198_);
lean_ctor_set(v___x_3265_, 3, v___x_3259_);
lean_ctor_set(v___x_3265_, 4, v___x_3261_);
lean_ctor_set(v___x_3265_, 5, v___x_3264_);
v___x_3282_ = l_Lean_isPrivateName(v_declName_3192_);
if (v___x_3282_ == 0)
{
v___y_3267_ = v___x_3173_;
goto v___jp_3266_;
}
else
{
v___y_3267_ = v___x_3172_;
goto v___jp_3266_;
}
v___jp_3266_:
{
lean_object* v___y_3268_; uint8_t v___y_3269_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v___f_3257_, v___y_3267_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
v___y_3268_ = _res.v0;
v___y_3269_ = _res.v1;
}
if (v___y_3269_ == 0)
{
lean_object* v___x_3270_; lean_object* v___y_3271_; uint8_t v___y_3272_; 
lean_dec(v___y_3268_);
v___x_3270_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v_declName_3192_);
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v___x_3270_, v_declName_3192_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
v___y_3271_ = _res.v0;
v___y_3272_ = _res.v1;
}
if (v___y_3272_ == 0)
{
lean_object* v___y_3273_; uint8_t v___y_3274_; uint8_t v___x_3275_; lean_object* v___y_3276_; uint8_t v___y_3277_; 
lean_dec(v___y_3271_);
lean_inc_n(v_declName_3192_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_declName_3192_, v___x_3265_, v___y_3202_, v___y_3204_);
v___y_3273_ = _res.v0;
v___y_3274_ = _res.v1;
}
lean_dec(v___y_3273_);
v___x_3275_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_setInlineAttribute(v_declName_3192_, v___x_3275_, v___y_3201_, v___y_3202_, v___y_3203_, v___y_3204_);
v___y_3276_ = _res.v0;
v___y_3277_ = _res.v1;
}
if (v___y_3277_ == 0)
{
lean_object* v___y_3278_; uint8_t v___y_3279_; 
lean_dec(v___y_3276_);
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v_declName_3192_, v___y_3203_, v___y_3204_);
v___y_3278_ = _res.v0;
v___y_3279_ = _res.v1;
}
if (v___y_3279_ == 0)
{
lean_dec(v___y_3278_);
return l_Lean_compileDecl(v___x_3255_, v___x_3173_, v___y_3203_, v___y_3204_);
}
else
{
lean_dec_ref(v___x_3255_);
struct lean_results_1 _res = {v___y_3278_, v___y_3279_};
return _res;
}
}
else
{
lean_dec_ref(v___x_3255_);
lean_dec(v_declName_3192_);
struct lean_results_1 _res = {v___y_3276_, v___y_3277_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_3265_, 6);
lean_dec_ref(v___x_3255_);
lean_dec(v_declName_3192_);
struct lean_results_1 _res = {v___y_3271_, v___y_3272_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_3265_, 6);
lean_dec_ref(v___x_3255_);
lean_dec(v_declName_3192_);
struct lean_results_1 _res = {v___y_3268_, v___y_3269_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_3286_; uint8_t v_tag_3287_; 
lean_dec(v___y_3244_);
lean_del_object(v___x_3216_);
lean_dec_ref(v_snd_3198_);
lean_dec(v_numParams_3197_);
lean_dec(v___x_3196_);
lean_dec(v_levelParams_3193_);
lean_dec(v_declName_3192_);
v_a_3286_ = lean_ctor_get(v___x_3246_, 0);
lean_inc(v_a_3286_);
lean_dec_ref_known(v___x_3246_, 1);
v_tag_3287_ = 1;
struct lean_results_1 _res = {v_a_3286_, v_tag_3287_};
return _res;
}
}
else
{
uint8_t v_tag_3288_; 
lean_del_object(v___x_3216_);
lean_dec_ref(v_snd_3198_);
lean_dec(v_numParams_3197_);
lean_dec(v___x_3196_);
lean_dec(v_levelParams_3193_);
lean_dec(v_declName_3192_);
v_tag_3288_ = 1;
struct lean_results_1 _res = {v___y_3244_, v_tag_3288_};
return _res;
}
}
else
{
uint8_t v_tag_3289_; 
lean_dec_ref(v___x_3225_);
lean_del_object(v___x_3216_);
lean_dec(v_snd_3214_);
lean_dec_ref(v_snd_3198_);
lean_dec(v_numParams_3197_);
lean_dec(v___x_3196_);
lean_dec(v_levelParams_3193_);
lean_dec(v_declName_3192_);
lean_dec_ref(v___x_3191_);
lean_dec_ref(v_alts_3187_);
lean_dec_ref(v_heq_3184_);
lean_dec_ref(v_params_3181_);
lean_dec_ref(v___x_3178_);
lean_dec_ref(v___x_3177_);
lean_dec_ref(v_is_3176_);
lean_dec_ref(v_motive_3170_);
v_tag_3289_ = 1;
struct lean_results_1 _res = {v___y_3229_, v_tag_3289_};
return _res;
}
}
else
{
uint8_t v_tag_3290_; 
lean_dec_ref(v___x_3225_);
lean_del_object(v___x_3216_);
lean_dec(v_snd_3214_);
lean_dec_ref(v_snd_3198_);
lean_dec(v_numParams_3197_);
lean_dec(v___x_3196_);
lean_dec(v_levelParams_3193_);
lean_dec(v_declName_3192_);
lean_dec_ref(v___x_3191_);
lean_dec_ref(v___x_3190_);
lean_dec_ref(v_alts_3187_);
lean_dec(v_tail_3186_);
lean_dec_ref(v_heq_3184_);
lean_dec_ref(v_params_3181_);
lean_dec_ref(v___x_3178_);
lean_dec_ref(v___x_3177_);
lean_dec_ref(v_is_3176_);
lean_dec_ref(v_motive_3170_);
v_tag_3290_ = 1;
struct lean_results_1 _res = {v___y_3227_, v_tag_3290_};
return _res;
}
}
}
else
{
uint8_t v_tag_3292_; 
lean_dec_ref(v_snd_3198_);
lean_dec(v_numParams_3197_);
lean_dec(v___x_3196_);
lean_dec(v_levelParams_3193_);
lean_dec(v_declName_3192_);
lean_dec_ref(v___x_3191_);
lean_dec_ref(v___x_3190_);
lean_dec_ref(v_alts_3187_);
lean_dec(v_tail_3186_);
lean_dec_ref(v_heq_3184_);
lean_dec_ref(v_params_3181_);
lean_dec(v___x_3180_);
lean_dec(v___x_3179_);
lean_dec_ref(v___x_3178_);
lean_dec_ref(v___x_3177_);
lean_dec_ref(v_is_3176_);
lean_dec_ref(v_motive_3170_);
v_tag_3292_ = 1;
struct lean_results_1 _res = {v___y_3211_, v_tag_3292_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3___boxed(lean_object** _args){
lean_object* v_motive_3293_ = _args[0];
lean_object* v___x_3294_ = _args[1];
lean_object* v___x_3295_ = _args[2];
lean_object* v___x_3296_ = _args[3];
lean_object* v___x_3297_ = _args[4];
lean_object* v_ism1_x27_3298_ = _args[5];
lean_object* v_is_3299_ = _args[6];
lean_object* v___x_3300_ = _args[7];
lean_object* v___x_3301_ = _args[8];
lean_object* v___x_3302_ = _args[9];
lean_object* v___x_3303_ = _args[10];
lean_object* v_params_3304_ = _args[11];
lean_object* v___x_3305_ = _args[12];
lean_object* v___x_3306_ = _args[13];
lean_object* v_heq_3307_ = _args[14];
lean_object* v_val_3308_ = _args[15];
lean_object* v_tail_3309_ = _args[16];
lean_object* v_alts_3310_ = _args[17];
lean_object* v_sz_3311_ = _args[18];
lean_object* v___x_3312_ = _args[19];
lean_object* v___x_3313_ = _args[20];
lean_object* v___x_3314_ = _args[21];
lean_object* v_declName_3315_ = _args[22];
lean_object* v_levelParams_3316_ = _args[23];
lean_object* v_numIndices_3317_ = _args[24];
lean_object* v___x_3318_ = _args[25];
lean_object* v___x_3319_ = _args[26];
lean_object* v_numParams_3320_ = _args[27];
lean_object* v_snd_3321_ = _args[28];
lean_object* v_ism2_x27_3322_ = _args[29];
lean_object* v_x_3323_ = _args[30];
lean_object* v___y_3324_ = _args[31];
lean_object* v___y_3325_ = _args[32];
lean_object* v___y_3326_ = _args[33];
lean_object* v___y_3327_ = _args[34];
lean_object* v___y_3328_ = _args[35];
_start:
{
uint8_t v___x_14873__boxed_3329_; uint8_t v___x_14874__boxed_3330_; uint8_t v___x_14875__boxed_3331_; size_t v_sz_boxed_3332_; size_t v___x_14884__boxed_3333_; lean_object* v_res_3334_; 
v___x_14873__boxed_3329_ = lean_unbox(v___x_3295_);
v___x_14874__boxed_3330_ = lean_unbox(v___x_3296_);
v___x_14875__boxed_3331_ = lean_unbox(v___x_3297_);
v_sz_boxed_3332_ = lean_unbox_usize(v_sz_3311_);
lean_dec(v_sz_3311_);
v___x_14884__boxed_3333_ = lean_unbox_usize(v___x_3312_);
lean_dec(v___x_3312_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__3(v_motive_3293_, v___x_3294_, v___x_14873__boxed_3329_, v___x_14874__boxed_3330_, v___x_14875__boxed_3331_, v_ism1_x27_3298_, v_is_3299_, v___x_3300_, v___x_3301_, v___x_3302_, v___x_3303_, v_params_3304_, v___x_3305_, v___x_3306_, v_heq_3307_, v_val_3308_, v_tail_3309_, v_alts_3310_, v_sz_boxed_3332_, v___x_14884__boxed_3333_, v___x_3313_, v___x_3314_, v_declName_3315_, v_levelParams_3316_, v_numIndices_3317_, v___x_3318_, v___x_3319_, v_numParams_3320_, v_snd_3321_, v_ism2_x27_3322_, v_x_3323_, v___y_3324_, v___y_3325_, v___y_3326_, v___y_3327_);
v_res_3334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3334_, 0, _res.v0);
}
lean_dec(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3324_);
lean_dec_ref(v_x_3323_);
lean_dec(v___x_3318_);
lean_dec(v_numIndices_3317_);
lean_dec_ref(v_val_3308_);
lean_dec_ref(v___x_3306_);
lean_dec_ref(v___x_3305_);
return v_res_3334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__4(lean_object* v_motive_3335_, lean_object* v___x_3336_, uint8_t v___x_3337_, uint8_t v___x_3338_, uint8_t v___x_3339_, lean_object* v_is_3340_, lean_object* v___x_3341_, lean_object* v___x_3342_, lean_object* v___x_3343_, lean_object* v___x_3344_, lean_object* v_params_3345_, lean_object* v___x_3346_, lean_object* v___x_3347_, lean_object* v_heq_3348_, lean_object* v_val_3349_, lean_object* v_tail_3350_, lean_object* v_alts_3351_, size_t v_sz_3352_, size_t v___x_3353_, lean_object* v___x_3354_, lean_object* v___x_3355_, lean_object* v_declName_3356_, lean_object* v_levelParams_3357_, lean_object* v_numIndices_3358_, lean_object* v___x_3359_, lean_object* v___x_3360_, lean_object* v_numParams_3361_, lean_object* v_snd_3362_, lean_object* v___x_3363_, lean_object* v___x_3364_, lean_object* v_ism1_x27_3365_, lean_object* v_x_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_){
_start:
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___f_3377_; 
v___x_3372_ = lean_box(v___x_3337_);
v___x_3373_ = lean_box(v___x_3338_);
v___x_3374_ = lean_box(v___x_3339_);
v___x_3375_ = lean_box_usize(v_sz_3352_);
v___x_3376_ = lean_box_usize(v___x_3353_);
v___f_3377_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__3___boxed), 36, 29);
lean_closure_set(v___f_3377_, 0, v_motive_3335_);
lean_closure_set(v___f_3377_, 1, v___x_3336_);
lean_closure_set(v___f_3377_, 2, v___x_3372_);
lean_closure_set(v___f_3377_, 3, v___x_3373_);
lean_closure_set(v___f_3377_, 4, v___x_3374_);
lean_closure_set(v___f_3377_, 5, v_ism1_x27_3365_);
lean_closure_set(v___f_3377_, 6, v_is_3340_);
lean_closure_set(v___f_3377_, 7, v___x_3341_);
lean_closure_set(v___f_3377_, 8, v___x_3342_);
lean_closure_set(v___f_3377_, 9, v___x_3343_);
lean_closure_set(v___f_3377_, 10, v___x_3344_);
lean_closure_set(v___f_3377_, 11, v_params_3345_);
lean_closure_set(v___f_3377_, 12, v___x_3346_);
lean_closure_set(v___f_3377_, 13, v___x_3347_);
lean_closure_set(v___f_3377_, 14, v_heq_3348_);
lean_closure_set(v___f_3377_, 15, v_val_3349_);
lean_closure_set(v___f_3377_, 16, v_tail_3350_);
lean_closure_set(v___f_3377_, 17, v_alts_3351_);
lean_closure_set(v___f_3377_, 18, v___x_3375_);
lean_closure_set(v___f_3377_, 19, v___x_3376_);
lean_closure_set(v___f_3377_, 20, v___x_3354_);
lean_closure_set(v___f_3377_, 21, v___x_3355_);
lean_closure_set(v___f_3377_, 22, v_declName_3356_);
lean_closure_set(v___f_3377_, 23, v_levelParams_3357_);
lean_closure_set(v___f_3377_, 24, v_numIndices_3358_);
lean_closure_set(v___f_3377_, 25, v___x_3359_);
lean_closure_set(v___f_3377_, 26, v___x_3360_);
lean_closure_set(v___f_3377_, 27, v_numParams_3361_);
lean_closure_set(v___f_3377_, 28, v_snd_3362_);
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_3363_, v___x_3364_, v___f_3377_, v___x_3337_, v___x_3337_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4___boxed(lean_object** _args){
lean_object* v_motive_3380_ = _args[0];
lean_object* v___x_3381_ = _args[1];
lean_object* v___x_3382_ = _args[2];
lean_object* v___x_3383_ = _args[3];
lean_object* v___x_3384_ = _args[4];
lean_object* v_is_3385_ = _args[5];
lean_object* v___x_3386_ = _args[6];
lean_object* v___x_3387_ = _args[7];
lean_object* v___x_3388_ = _args[8];
lean_object* v___x_3389_ = _args[9];
lean_object* v_params_3390_ = _args[10];
lean_object* v___x_3391_ = _args[11];
lean_object* v___x_3392_ = _args[12];
lean_object* v_heq_3393_ = _args[13];
lean_object* v_val_3394_ = _args[14];
lean_object* v_tail_3395_ = _args[15];
lean_object* v_alts_3396_ = _args[16];
lean_object* v_sz_3397_ = _args[17];
lean_object* v___x_3398_ = _args[18];
lean_object* v___x_3399_ = _args[19];
lean_object* v___x_3400_ = _args[20];
lean_object* v_declName_3401_ = _args[21];
lean_object* v_levelParams_3402_ = _args[22];
lean_object* v_numIndices_3403_ = _args[23];
lean_object* v___x_3404_ = _args[24];
lean_object* v___x_3405_ = _args[25];
lean_object* v_numParams_3406_ = _args[26];
lean_object* v_snd_3407_ = _args[27];
lean_object* v___x_3408_ = _args[28];
lean_object* v___x_3409_ = _args[29];
lean_object* v_ism1_x27_3410_ = _args[30];
lean_object* v_x_3411_ = _args[31];
lean_object* v___y_3412_ = _args[32];
lean_object* v___y_3413_ = _args[33];
lean_object* v___y_3414_ = _args[34];
lean_object* v___y_3415_ = _args[35];
lean_object* v___y_3416_ = _args[36];
_start:
{
uint8_t v___x_15124__boxed_3417_; uint8_t v___x_15125__boxed_3418_; uint8_t v___x_15126__boxed_3419_; size_t v_sz_boxed_3420_; size_t v___x_15135__boxed_3421_; lean_object* v_res_3422_; 
v___x_15124__boxed_3417_ = lean_unbox(v___x_3382_);
v___x_15125__boxed_3418_ = lean_unbox(v___x_3383_);
v___x_15126__boxed_3419_ = lean_unbox(v___x_3384_);
v_sz_boxed_3420_ = lean_unbox_usize(v_sz_3397_);
lean_dec(v_sz_3397_);
v___x_15135__boxed_3421_ = lean_unbox_usize(v___x_3398_);
lean_dec(v___x_3398_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__4(v_motive_3380_, v___x_3381_, v___x_15124__boxed_3417_, v___x_15125__boxed_3418_, v___x_15126__boxed_3419_, v_is_3385_, v___x_3386_, v___x_3387_, v___x_3388_, v___x_3389_, v_params_3390_, v___x_3391_, v___x_3392_, v_heq_3393_, v_val_3394_, v_tail_3395_, v_alts_3396_, v_sz_boxed_3420_, v___x_15135__boxed_3421_, v___x_3399_, v___x_3400_, v_declName_3401_, v_levelParams_3402_, v_numIndices_3403_, v___x_3404_, v___x_3405_, v_numParams_3406_, v_snd_3407_, v___x_3408_, v___x_3409_, v_ism1_x27_3410_, v_x_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_);
v_res_3422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3422_, 0, _res.v0);
}
lean_dec(v___y_3415_);
lean_dec_ref(v___y_3414_);
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
lean_dec_ref(v_x_3411_);
return v_res_3422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__5(lean_object* v_numIndices_3423_, lean_object* v___x_3424_, lean_object* v_motive_3425_, lean_object* v___x_3426_, uint8_t v___x_3427_, uint8_t v___x_3428_, uint8_t v___x_3429_, lean_object* v_is_3430_, lean_object* v___x_3431_, lean_object* v___x_3432_, lean_object* v___x_3433_, lean_object* v___x_3434_, lean_object* v_params_3435_, lean_object* v___x_3436_, lean_object* v___x_3437_, lean_object* v_heq_3438_, lean_object* v_val_3439_, lean_object* v_tail_3440_, size_t v_sz_3441_, size_t v___x_3442_, lean_object* v___x_3443_, lean_object* v___x_3444_, lean_object* v_declName_3445_, lean_object* v_levelParams_3446_, lean_object* v___x_3447_, lean_object* v___x_3448_, lean_object* v_numParams_3449_, lean_object* v_snd_3450_, lean_object* v___x_3451_, lean_object* v_alts_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_){
_start:
{
lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v___f_3465_; 
v___x_3458_ = lean_nat_add(v_numIndices_3423_, v___x_3424_);
v___x_3459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3459_, 0, v___x_3458_);
v___x_3460_ = lean_box(v___x_3427_);
v___x_3461_ = lean_box(v___x_3428_);
v___x_3462_ = lean_box(v___x_3429_);
v___x_3463_ = lean_box_usize(v_sz_3441_);
v___x_3464_ = lean_box_usize(v___x_3442_);
lean_inc_ref(v___x_3459_);
lean_inc_ref(v___x_3451_);
v___f_3465_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__4___boxed), 37, 30);
lean_closure_set(v___f_3465_, 0, v_motive_3425_);
lean_closure_set(v___f_3465_, 1, v___x_3426_);
lean_closure_set(v___f_3465_, 2, v___x_3460_);
lean_closure_set(v___f_3465_, 3, v___x_3461_);
lean_closure_set(v___f_3465_, 4, v___x_3462_);
lean_closure_set(v___f_3465_, 5, v_is_3430_);
lean_closure_set(v___f_3465_, 6, v___x_3431_);
lean_closure_set(v___f_3465_, 7, v___x_3432_);
lean_closure_set(v___f_3465_, 8, v___x_3433_);
lean_closure_set(v___f_3465_, 9, v___x_3434_);
lean_closure_set(v___f_3465_, 10, v_params_3435_);
lean_closure_set(v___f_3465_, 11, v___x_3436_);
lean_closure_set(v___f_3465_, 12, v___x_3437_);
lean_closure_set(v___f_3465_, 13, v_heq_3438_);
lean_closure_set(v___f_3465_, 14, v_val_3439_);
lean_closure_set(v___f_3465_, 15, v_tail_3440_);
lean_closure_set(v___f_3465_, 16, v_alts_3452_);
lean_closure_set(v___f_3465_, 17, v___x_3463_);
lean_closure_set(v___f_3465_, 18, v___x_3464_);
lean_closure_set(v___f_3465_, 19, v___x_3443_);
lean_closure_set(v___f_3465_, 20, v___x_3444_);
lean_closure_set(v___f_3465_, 21, v_declName_3445_);
lean_closure_set(v___f_3465_, 22, v_levelParams_3446_);
lean_closure_set(v___f_3465_, 23, v_numIndices_3423_);
lean_closure_set(v___f_3465_, 24, v___x_3447_);
lean_closure_set(v___f_3465_, 25, v___x_3448_);
lean_closure_set(v___f_3465_, 26, v_numParams_3449_);
lean_closure_set(v___f_3465_, 27, v_snd_3450_);
lean_closure_set(v___f_3465_, 28, v___x_3451_);
lean_closure_set(v___f_3465_, 29, v___x_3459_);
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_3451_, v___x_3459_, v___f_3465_, v___x_3427_, v___x_3427_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5___boxed(lean_object** _args){
lean_object* v_numIndices_3468_ = _args[0];
lean_object* v___x_3469_ = _args[1];
lean_object* v_motive_3470_ = _args[2];
lean_object* v___x_3471_ = _args[3];
lean_object* v___x_3472_ = _args[4];
lean_object* v___x_3473_ = _args[5];
lean_object* v___x_3474_ = _args[6];
lean_object* v_is_3475_ = _args[7];
lean_object* v___x_3476_ = _args[8];
lean_object* v___x_3477_ = _args[9];
lean_object* v___x_3478_ = _args[10];
lean_object* v___x_3479_ = _args[11];
lean_object* v_params_3480_ = _args[12];
lean_object* v___x_3481_ = _args[13];
lean_object* v___x_3482_ = _args[14];
lean_object* v_heq_3483_ = _args[15];
lean_object* v_val_3484_ = _args[16];
lean_object* v_tail_3485_ = _args[17];
lean_object* v_sz_3486_ = _args[18];
lean_object* v___x_3487_ = _args[19];
lean_object* v___x_3488_ = _args[20];
lean_object* v___x_3489_ = _args[21];
lean_object* v_declName_3490_ = _args[22];
lean_object* v_levelParams_3491_ = _args[23];
lean_object* v___x_3492_ = _args[24];
lean_object* v___x_3493_ = _args[25];
lean_object* v_numParams_3494_ = _args[26];
lean_object* v_snd_3495_ = _args[27];
lean_object* v___x_3496_ = _args[28];
lean_object* v_alts_3497_ = _args[29];
lean_object* v___y_3498_ = _args[30];
lean_object* v___y_3499_ = _args[31];
lean_object* v___y_3500_ = _args[32];
lean_object* v___y_3501_ = _args[33];
lean_object* v___y_3502_ = _args[34];
_start:
{
uint8_t v___x_15221__boxed_3503_; uint8_t v___x_15222__boxed_3504_; uint8_t v___x_15223__boxed_3505_; size_t v_sz_boxed_3506_; size_t v___x_15232__boxed_3507_; lean_object* v_res_3508_; 
v___x_15221__boxed_3503_ = lean_unbox(v___x_3472_);
v___x_15222__boxed_3504_ = lean_unbox(v___x_3473_);
v___x_15223__boxed_3505_ = lean_unbox(v___x_3474_);
v_sz_boxed_3506_ = lean_unbox_usize(v_sz_3486_);
lean_dec(v_sz_3486_);
v___x_15232__boxed_3507_ = lean_unbox_usize(v___x_3487_);
lean_dec(v___x_3487_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__5(v_numIndices_3468_, v___x_3469_, v_motive_3470_, v___x_3471_, v___x_15221__boxed_3503_, v___x_15222__boxed_3504_, v___x_15223__boxed_3505_, v_is_3475_, v___x_3476_, v___x_3477_, v___x_3478_, v___x_3479_, v_params_3480_, v___x_3481_, v___x_3482_, v_heq_3483_, v_val_3484_, v_tail_3485_, v_sz_boxed_3506_, v___x_15232__boxed_3507_, v___x_3488_, v___x_3489_, v_declName_3490_, v_levelParams_3491_, v___x_3492_, v___x_3493_, v_numParams_3494_, v_snd_3495_, v___x_3496_, v_alts_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_);
v_res_3508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3508_, 0, _res.v0);
}
lean_dec(v___y_3501_);
lean_dec_ref(v___y_3500_);
lean_dec(v___y_3499_);
lean_dec_ref(v___y_3498_);
lean_dec(v___x_3469_);
return v_res_3508_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed(lean_object* v_acc_3509_, lean_object* v_declInfos_3510_, lean_object* v_k_3511_, lean_object* v_kind_3512_, lean_object* v_x_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_){
_start:
{
uint8_t v_kind_boxed_3519_; lean_object* v_res_3520_; 
v_kind_boxed_3519_ = lean_unbox(v_kind_3512_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(v_acc_3509_, v_declInfos_3510_, v_k_3511_, v_kind_boxed_3519_, v_x_3513_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_);
v_res_3520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3520_, 0, _res.v0);
}
lean_dec(v___y_3517_);
lean_dec_ref(v___y_3516_);
lean_dec(v___y_3515_);
lean_dec_ref(v___y_3514_);
return v_res_3520_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(lean_object* v_declInfos_3521_, lean_object* v_k_3522_, uint8_t v_kind_3523_, lean_object* v_acc_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_){
_start:
{
lean_object* v___x_3530_; lean_object* v_toApplicative_3531_; lean_object* v_toFunctor_3532_; lean_object* v_toSeq_3533_; lean_object* v_toSeqLeft_3534_; lean_object* v_toSeqRight_3535_; lean_object* v___f_3536_; lean_object* v___f_3537_; lean_object* v___f_3538_; lean_object* v___f_3539_; lean_object* v___x_3540_; lean_object* v___f_3541_; lean_object* v___f_3542_; lean_object* v___f_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v_toApplicative_3547_; lean_object* v___x_3549_; uint8_t v_isShared_3550_; uint8_t v_isSharedCheck_3600_; 
v___x_3530_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1);
v_toApplicative_3531_ = lean_ctor_get(v___x_3530_, 0);
v_toFunctor_3532_ = lean_ctor_get(v_toApplicative_3531_, 0);
v_toSeq_3533_ = lean_ctor_get(v_toApplicative_3531_, 2);
v_toSeqLeft_3534_ = lean_ctor_get(v_toApplicative_3531_, 3);
v_toSeqRight_3535_ = lean_ctor_get(v_toApplicative_3531_, 4);
v___f_3536_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2));
v___f_3537_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3));
lean_inc_ref_n(v_toFunctor_3532_, 2);
v___f_3538_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3538_, 0, v_toFunctor_3532_);
v___f_3539_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3539_, 0, v_toFunctor_3532_);
v___x_3540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3540_, 0, v___f_3538_);
lean_ctor_set(v___x_3540_, 1, v___f_3539_);
lean_inc(v_toSeqRight_3535_);
v___f_3541_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3541_, 0, v_toSeqRight_3535_);
lean_inc(v_toSeqLeft_3534_);
v___f_3542_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3542_, 0, v_toSeqLeft_3534_);
lean_inc(v_toSeq_3533_);
v___f_3543_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3543_, 0, v_toSeq_3533_);
v___x_3544_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3544_, 0, v___x_3540_);
lean_ctor_set(v___x_3544_, 1, v___f_3536_);
lean_ctor_set(v___x_3544_, 2, v___f_3543_);
lean_ctor_set(v___x_3544_, 3, v___f_3542_);
lean_ctor_set(v___x_3544_, 4, v___f_3541_);
v___x_3545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3545_, 0, v___x_3544_);
lean_ctor_set(v___x_3545_, 1, v___f_3537_);
v___x_3546_ = l_StateRefT_x27_instMonad___redArg(v___x_3545_);
v_toApplicative_3547_ = lean_ctor_get(v___x_3546_, 0);
v_isSharedCheck_3600_ = !lean_is_exclusive(v___x_3546_);
if (v_isSharedCheck_3600_ == 0)
{
lean_object* v_unused_3601_; 
v_unused_3601_ = lean_ctor_get(v___x_3546_, 1);
lean_dec(v_unused_3601_);
v___x_3549_ = v___x_3546_;
v_isShared_3550_ = v_isSharedCheck_3600_;
goto v_resetjp_3548_;
}
else
{
lean_inc(v_toApplicative_3547_);
lean_dec(v___x_3546_);
v___x_3549_ = lean_box(0);
v_isShared_3550_ = v_isSharedCheck_3600_;
goto v_resetjp_3548_;
}
v_resetjp_3548_:
{
lean_object* v_toFunctor_3551_; lean_object* v_toSeq_3552_; lean_object* v_toSeqLeft_3553_; lean_object* v_toSeqRight_3554_; lean_object* v___x_3556_; uint8_t v_isShared_3557_; uint8_t v_isSharedCheck_3598_; 
v_toFunctor_3551_ = lean_ctor_get(v_toApplicative_3547_, 0);
v_toSeq_3552_ = lean_ctor_get(v_toApplicative_3547_, 2);
v_toSeqLeft_3553_ = lean_ctor_get(v_toApplicative_3547_, 3);
v_toSeqRight_3554_ = lean_ctor_get(v_toApplicative_3547_, 4);
v_isSharedCheck_3598_ = !lean_is_exclusive(v_toApplicative_3547_);
if (v_isSharedCheck_3598_ == 0)
{
lean_object* v_unused_3599_; 
v_unused_3599_ = lean_ctor_get(v_toApplicative_3547_, 1);
lean_dec(v_unused_3599_);
v___x_3556_ = v_toApplicative_3547_;
v_isShared_3557_ = v_isSharedCheck_3598_;
goto v_resetjp_3555_;
}
else
{
lean_inc(v_toSeqRight_3554_);
lean_inc(v_toSeqLeft_3553_);
lean_inc(v_toSeq_3552_);
lean_inc(v_toFunctor_3551_);
lean_dec(v_toApplicative_3547_);
v___x_3556_ = lean_box(0);
v_isShared_3557_ = v_isSharedCheck_3598_;
goto v_resetjp_3555_;
}
v_resetjp_3555_:
{
lean_object* v___f_3558_; lean_object* v___f_3559_; lean_object* v___f_3560_; lean_object* v___f_3561_; lean_object* v___x_3562_; lean_object* v___f_3563_; lean_object* v___f_3564_; lean_object* v___f_3565_; lean_object* v___x_3567_; 
v___f_3558_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4));
v___f_3559_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5));
lean_inc_ref(v_toFunctor_3551_);
v___f_3560_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3560_, 0, v_toFunctor_3551_);
v___f_3561_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3561_, 0, v_toFunctor_3551_);
v___x_3562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3562_, 0, v___f_3560_);
lean_ctor_set(v___x_3562_, 1, v___f_3561_);
v___f_3563_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3563_, 0, v_toSeqRight_3554_);
v___f_3564_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3564_, 0, v_toSeqLeft_3553_);
v___f_3565_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3565_, 0, v_toSeq_3552_);
if (v_isShared_3557_ == 0)
{
lean_ctor_set(v___x_3556_, 4, v___f_3563_);
lean_ctor_set(v___x_3556_, 3, v___f_3564_);
lean_ctor_set(v___x_3556_, 2, v___f_3565_);
lean_ctor_set(v___x_3556_, 1, v___f_3558_);
lean_ctor_set(v___x_3556_, 0, v___x_3562_);
v___x_3567_ = v___x_3556_;
goto v_reusejp_3566_;
}
else
{
lean_object* v_reuseFailAlloc_3597_; 
v_reuseFailAlloc_3597_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3597_, 0, v___x_3562_);
lean_ctor_set(v_reuseFailAlloc_3597_, 1, v___f_3558_);
lean_ctor_set(v_reuseFailAlloc_3597_, 2, v___f_3565_);
lean_ctor_set(v_reuseFailAlloc_3597_, 3, v___f_3564_);
lean_ctor_set(v_reuseFailAlloc_3597_, 4, v___f_3563_);
v___x_3567_ = v_reuseFailAlloc_3597_;
goto v_reusejp_3566_;
}
v_reusejp_3566_:
{
lean_object* v___x_3569_; 
if (v_isShared_3550_ == 0)
{
lean_ctor_set(v___x_3549_, 1, v___f_3559_);
lean_ctor_set(v___x_3549_, 0, v___x_3567_);
v___x_3569_ = v___x_3549_;
goto v_reusejp_3568_;
}
else
{
lean_object* v_reuseFailAlloc_3596_; 
v_reuseFailAlloc_3596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3596_, 0, v___x_3567_);
lean_ctor_set(v_reuseFailAlloc_3596_, 1, v___f_3559_);
v___x_3569_ = v_reuseFailAlloc_3596_;
goto v_reusejp_3568_;
}
v_reusejp_3568_:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; uint8_t v___x_3572_; 
v___x_3570_ = lean_array_get_size(v_acc_3524_);
v___x_3571_ = lean_array_get_size(v_declInfos_3521_);
v___x_3572_ = lean_nat_dec_lt(v___x_3570_, v___x_3571_);
if (v___x_3572_ == 0)
{
lean_object* v___x_3573_; 
lean_dec_ref(v___x_3569_);
lean_dec_ref(v_declInfos_3521_);
lean_inc(v___y_3528_);
lean_inc_ref(v___y_3527_);
lean_inc(v___y_3526_);
lean_inc_ref(v___y_3525_);
v___x_3573_ = lean_apply_6(v_k_3522_, v_acc_3524_, v___y_3525_, v___y_3526_, v___y_3527_, v___y_3528_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3573_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3573_);
lean_dec_ref(v___x_3573_);
return _res;
}
else
{
lean_object* v___x_3574_; uint8_t v___x_3575_; lean_object* v___x_3576_; lean_object* v___f_3577_; lean_object* v___f_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v_snd_3583_; lean_object* v_fst_3584_; lean_object* v_fst_3585_; lean_object* v_snd_3586_; lean_object* v___x_3587_; lean_object* v___f_3588_; lean_object* v___x_3589_; 
v___x_3574_ = lean_box(0);
v___x_3575_ = 0;
v___x_3576_ = l_Lean_instInhabitedExpr;
v___f_3577_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3577_, 0, v___x_3569_);
lean_closure_set(v___f_3577_, 1, v___x_3576_);
v___f_3578_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3578_, 0, v___f_3577_);
v___x_3579_ = lean_box(v___x_3575_);
v___x_3580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3580_, 0, v___x_3579_);
lean_ctor_set(v___x_3580_, 1, v___f_3578_);
v___x_3581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3581_, 0, v___x_3574_);
lean_ctor_set(v___x_3581_, 1, v___x_3580_);
v___x_3582_ = lean_array_get(v___x_3581_, v_declInfos_3521_, v___x_3570_);
lean_dec_ref_known(v___x_3581_, 2);
v_snd_3583_ = lean_ctor_get(v___x_3582_, 1);
lean_inc(v_snd_3583_);
v_fst_3584_ = lean_ctor_get(v___x_3582_, 0);
lean_inc(v_fst_3584_);
lean_dec(v___x_3582_);
v_fst_3585_ = lean_ctor_get(v_snd_3583_, 0);
lean_inc(v_fst_3585_);
v_snd_3586_ = lean_ctor_get(v_snd_3583_, 1);
lean_inc(v_snd_3586_);
lean_dec(v_snd_3583_);
v___x_3587_ = lean_box(v_kind_3523_);
lean_inc_ref(v_acc_3524_);
v___f_3588_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3588_, 0, v_acc_3524_);
lean_closure_set(v___f_3588_, 1, v_declInfos_3521_);
lean_closure_set(v___f_3588_, 2, v_k_3522_);
lean_closure_set(v___f_3588_, 3, v___x_3587_);
lean_inc(v___y_3528_);
lean_inc_ref(v___y_3527_);
lean_inc(v___y_3526_);
lean_inc_ref(v___y_3525_);
v___x_3589_ = lean_apply_6(v_snd_3586_, v_acc_3524_, v___y_3525_, v___y_3526_, v___y_3527_, v___y_3528_, lean_box(0));
if (lean_ptr_tag(v___x_3589_) == 0)
{
lean_object* v_a_3590_; uint8_t v___x_3591_; 
v_a_3590_ = lean_ctor_get(v___x_3589_, 0);
lean_inc(v_a_3590_);
lean_dec_ref_known(v___x_3589_, 1);
v___x_3591_ = lean_unbox(v_fst_3585_);
lean_dec(v_fst_3585_);
return l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_fst_3584_, v___x_3591_, v_a_3590_, v___f_3588_, v_kind_3523_, v___y_3525_, v___y_3526_, v___y_3527_, v___y_3528_);
}
else
{
lean_object* v_a_3594_; uint8_t v_tag_3595_; 
lean_dec_ref(v___f_3588_);
lean_dec(v_fst_3585_);
lean_dec(v_fst_3584_);
v_a_3594_ = lean_ctor_get(v___x_3589_, 0);
lean_inc(v_a_3594_);
lean_dec_ref_known(v___x_3589_, 1);
v_tag_3595_ = 1;
struct lean_results_1 _res = {v_a_3594_, v_tag_3595_};
return _res;
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(lean_object* v_acc_3602_, lean_object* v_declInfos_3603_, lean_object* v_k_3604_, uint8_t v_kind_3605_, lean_object* v_x_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_){
_start:
{
lean_object* v___x_3612_; 
v___x_3612_ = lean_array_push(v_acc_3602_, v_x_3606_);
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3603_, v_k_3604_, v_kind_3605_, v___x_3612_, v___y_3607_, v___y_3608_, v___y_3609_, v___y_3610_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___boxed(lean_object* v_declInfos_3615_, lean_object* v_k_3616_, lean_object* v_kind_3617_, lean_object* v_acc_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_){
_start:
{
uint8_t v_kind_boxed_3624_; lean_object* v_res_3625_; 
v_kind_boxed_3624_ = lean_unbox(v_kind_3617_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3615_, v_k_3616_, v_kind_boxed_3624_, v_acc_3618_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_);
v_res_3625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3625_, 0, _res.v0);
}
lean_dec(v___y_3622_);
lean_dec_ref(v___y_3621_);
lean_dec(v___y_3620_);
lean_dec_ref(v___y_3619_);
return v_res_3625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(lean_object* v_declInfos_3626_, lean_object* v_k_3627_, uint8_t v_kind_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_){
_start:
{
lean_object* v___x_3634_; 
v___x_3634_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
return l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3626_, v_k_3627_, v_kind_3628_, v___x_3634_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5___boxed(lean_object* v_declInfos_3637_, lean_object* v_k_3638_, lean_object* v_kind_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_){
_start:
{
uint8_t v_kind_boxed_3645_; lean_object* v_res_3646_; 
v_kind_boxed_3645_ = lean_unbox(v_kind_3639_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(v_declInfos_3637_, v_k_3638_, v_kind_boxed_3645_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
v_res_3646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3646_, 0, _res.v0);
}
lean_dec(v___y_3643_);
lean_dec_ref(v___y_3642_);
lean_dec(v___y_3641_);
lean_dec_ref(v___y_3640_);
return v_res_3646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(lean_object* v_declInfos_3647_, lean_object* v_k_3648_, uint8_t v_kind_3649_, lean_object* v___y_3650_, lean_object* v___y_3651_, lean_object* v___y_3652_, lean_object* v___y_3653_){
_start:
{
size_t v_sz_3655_; size_t v___x_3656_; lean_object* v___x_3657_; 
v_sz_3655_ = lean_array_size(v_declInfos_3647_);
v___x_3656_ = ((size_t)0ULL);
v___x_3657_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_3655_, v___x_3656_, v_declInfos_3647_);
return l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(v___x_3657_, v_k_3648_, v_kind_3649_, v___y_3650_, v___y_3651_, v___y_3652_, v___y_3653_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4___boxed(lean_object* v_declInfos_3660_, lean_object* v_k_3661_, lean_object* v_kind_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_){
_start:
{
uint8_t v_kind_boxed_3668_; lean_object* v_res_3669_; 
v_kind_boxed_3668_ = lean_unbox(v_kind_3662_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(v_declInfos_3660_, v_k_3661_, v_kind_boxed_3668_, v___y_3663_, v___y_3664_, v___y_3665_, v___y_3666_);
v_res_3669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3669_, 0, _res.v0);
}
lean_dec(v___y_3666_);
lean_dec_ref(v___y_3665_);
lean_dec(v___y_3664_);
lean_dec_ref(v___y_3663_);
return v_res_3669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(lean_object* v_declInfos_3670_, lean_object* v_k_3671_, uint8_t v_kind_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_){
_start:
{
size_t v_sz_3678_; size_t v___x_3679_; lean_object* v___x_3680_; 
v_sz_3678_ = lean_array_size(v_declInfos_3670_);
v___x_3679_ = ((size_t)0ULL);
v___x_3680_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_3678_, v___x_3679_, v_declInfos_3670_);
return l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(v___x_3680_, v_k_3671_, v_kind_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4___boxed(lean_object* v_declInfos_3683_, lean_object* v_k_3684_, lean_object* v_kind_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_){
_start:
{
uint8_t v_kind_boxed_3691_; lean_object* v_res_3692_; 
v_kind_boxed_3691_ = lean_unbox(v_kind_3685_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(v_declInfos_3683_, v_k_3684_, v_kind_boxed_3691_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_);
v_res_3692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3692_, 0, _res.v0);
}
lean_dec(v___y_3689_);
lean_dec_ref(v___y_3688_);
lean_dec(v___y_3687_);
lean_dec_ref(v___y_3686_);
return v_res_3692_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; 
v___x_3695_ = lean_box(0);
v___x_3696_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0));
v___x_3697_ = l_Lean_mkConst(v___x_3696_, v___x_3695_);
return v___x_3697_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(lean_object* v___x_3698_, lean_object* v_v_3699_, lean_object* v___x_3700_, lean_object* v___x_3701_, lean_object* v___x_3702_, lean_object* v_motive_3703_, uint8_t v___x_3704_, uint8_t v___x_3705_, uint8_t v___x_3706_, lean_object* v_zs12_3707_, lean_object* v_is_3708_, lean_object* v_fields1_3709_, lean_object* v_fields2_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_){
_start:
{
lean_object* v___y_3717_; lean_object* v___y_3718_; lean_object* v_e_3726_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___y_3739_; uint8_t v___y_3740_; 
lean_inc_ref(v___x_3702_);
v___x_3736_ = l_Lean_mkAppN(v___x_3702_, v_fields1_3709_);
v___x_3737_ = l_Lean_mkAppN(v___x_3702_, v_fields2_3710_);
lean_inc(v___x_3700_);
v___x_3738_ = l_Lean_mkNatLit(v___x_3700_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___x_3738_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_);
v___y_3739_ = _res.v0;
v___y_3740_ = _res.v1;
}
if (v___y_3740_ == 0)
{
lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___y_3748_; uint8_t v___y_3749_; 
v___x_3741_ = lean_unsigned_to_nat(3u);
v___x_3742_ = lean_mk_empty_array_with_capacity(v___x_3741_);
v___x_3743_ = lean_array_push(v___x_3742_, v___x_3736_);
v___x_3744_ = lean_array_push(v___x_3743_, v___x_3737_);
v___x_3745_ = lean_array_push(v___x_3744_, v___y_3739_);
v___x_3746_ = l_Array_append___redArg(v_is_3708_, v___x_3745_);
lean_dec_ref(v___x_3745_);
v___x_3747_ = l_Lean_mkAppN(v_motive_3703_, v___x_3746_);
lean_dec_ref(v___x_3746_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_zs12_3707_, v___x_3747_, v___x_3704_, v___x_3705_, v___x_3705_, v___x_3706_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_);
v___y_3748_ = _res.v0;
v___y_3749_ = _res.v1;
}
if (v___y_3749_ == 0)
{
lean_object* v___x_3750_; uint8_t v___x_3751_; 
v___x_3750_ = lean_array_get_size(v_zs12_3707_);
v___x_3751_ = lean_nat_dec_eq(v___x_3750_, v___x_3698_);
if (v___x_3751_ == 0)
{
v_e_3726_ = v___y_3748_;
goto v___jp_3725_;
}
else
{
lean_object* v___x_3752_; lean_object* v___y_3753_; uint8_t v___y_3754_; 
v___x_3752_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___x_3752_, v___y_3748_, v___y_3713_, v___y_3714_);
v___y_3753_ = _res.v0;
v___y_3754_ = _res.v1;
}
if (v___y_3754_ == 0)
{
v_e_3726_ = v___y_3753_;
goto v___jp_3725_;
}
else
{
uint8_t v_tag_3755_; 
lean_dec(v___x_3700_);
lean_dec(v_v_3699_);
lean_dec(v___x_3698_);
v_tag_3755_ = 1;
struct lean_results_1 _res = {v___y_3753_, v_tag_3755_};
return _res;
}
}
}
else
{
uint8_t v_tag_3756_; 
lean_dec(v___x_3700_);
lean_dec(v_v_3699_);
lean_dec(v___x_3698_);
v_tag_3756_ = 1;
struct lean_results_1 _res = {v___y_3748_, v_tag_3756_};
return _res;
}
}
else
{
uint8_t v_tag_3757_; 
lean_dec_ref(v___x_3737_);
lean_dec_ref(v___x_3736_);
lean_dec_ref(v_is_3708_);
lean_dec_ref(v_motive_3703_);
lean_dec(v___x_3700_);
lean_dec(v_v_3699_);
lean_dec(v___x_3698_);
v_tag_3757_ = 1;
struct lean_results_1 _res = {v___y_3739_, v_tag_3757_};
return _res;
}
v___jp_3716_:
{
lean_object* v___x_3719_; uint8_t v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; uint8_t v_tag_3724_; 
v___x_3719_ = lean_array_get_size(v_zs12_3707_);
v___x_3720_ = lean_nat_dec_eq(v___x_3719_, v___x_3698_);
v___x_3721_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3721_, 0, v___x_3719_);
lean_ctor_set(v___x_3721_, 1, v___x_3698_);
lean_ctor_set_uint8(v___x_3721_, sizeof(void*)*2, v___x_3720_);
v___x_3722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3722_, 0, v___y_3718_);
lean_ctor_set(v___x_3722_, 1, v___y_3717_);
v___x_3723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3723_, 0, v___x_3722_);
lean_ctor_set(v___x_3723_, 1, v___x_3721_);
v_tag_3724_ = 0;
struct lean_results_1 _res = {v___x_3723_, v_tag_3724_};
return _res;
}
v___jp_3725_:
{
if (lean_obj_tag(v_v_3699_) == 1)
{
lean_object* v_str_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; 
lean_dec(v___x_3700_);
v_str_3727_ = lean_ctor_get(v_v_3699_, 1);
lean_inc_ref(v_str_3727_);
lean_dec_ref_known(v_v_3699_, 2);
v___x_3728_ = lean_box(0);
v___x_3729_ = l_Lean_Name_str___override(v___x_3728_, v_str_3727_);
v___y_3717_ = v_e_3726_;
v___y_3718_ = v___x_3729_;
goto v___jp_3716_;
}
else
{
lean_object* v___x_3730_; lean_object* v___x_3731_; lean_object* v___x_3732_; lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; 
lean_dec(v_v_3699_);
v___x_3730_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0));
v___x_3731_ = lean_nat_add(v___x_3700_, v___x_3701_);
lean_dec(v___x_3700_);
v___x_3732_ = l_Nat_reprFast(v___x_3731_);
lean_dec(v___x_3731_);
v___x_3733_ = lean_string_append(v___x_3730_, v___x_3732_);
lean_dec_ref(v___x_3732_);
v___x_3734_ = lean_box(0);
v___x_3735_ = l_Lean_Name_str___override(v___x_3734_, v___x_3733_);
v___y_3717_ = v_e_3726_;
v___y_3718_ = v___x_3735_;
goto v___jp_3716_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_3758_ = _args[0];
lean_object* v_v_3759_ = _args[1];
lean_object* v___x_3760_ = _args[2];
lean_object* v___x_3761_ = _args[3];
lean_object* v___x_3762_ = _args[4];
lean_object* v_motive_3763_ = _args[5];
lean_object* v___x_3764_ = _args[6];
lean_object* v___x_3765_ = _args[7];
lean_object* v___x_3766_ = _args[8];
lean_object* v_zs12_3767_ = _args[9];
lean_object* v_is_3768_ = _args[10];
lean_object* v_fields1_3769_ = _args[11];
lean_object* v_fields2_3770_ = _args[12];
lean_object* v___y_3771_ = _args[13];
lean_object* v___y_3772_ = _args[14];
lean_object* v___y_3773_ = _args[15];
lean_object* v___y_3774_ = _args[16];
lean_object* v___y_3775_ = _args[17];
_start:
{
uint8_t v___x_15589__boxed_3776_; uint8_t v___x_15590__boxed_3777_; uint8_t v___x_15591__boxed_3778_; lean_object* v_res_3779_; 
v___x_15589__boxed_3776_ = lean_unbox(v___x_3764_);
v___x_15590__boxed_3777_ = lean_unbox(v___x_3765_);
v___x_15591__boxed_3778_ = lean_unbox(v___x_3766_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(v___x_3758_, v_v_3759_, v___x_3760_, v___x_3761_, v___x_3762_, v_motive_3763_, v___x_15589__boxed_3776_, v___x_15590__boxed_3777_, v___x_15591__boxed_3778_, v_zs12_3767_, v_is_3768_, v_fields1_3769_, v_fields2_3770_, v___y_3771_, v___y_3772_, v___y_3773_, v___y_3774_);
v_res_3779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3779_, 0, _res.v0);
}
lean_dec(v___y_3774_);
lean_dec_ref(v___y_3773_);
lean_dec(v___y_3772_);
lean_dec_ref(v___y_3771_);
lean_dec_ref(v_fields2_3770_);
lean_dec_ref(v_fields1_3769_);
lean_dec_ref(v_zs12_3767_);
lean_dec(v___x_3761_);
return v_res_3779_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(lean_object* v_tail_3780_, lean_object* v_params_3781_, lean_object* v_motive_3782_, size_t v_sz_3783_, size_t v_i_3784_, lean_object* v_bs_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_){
_start:
{
uint8_t v___x_3791_; 
v___x_3791_ = lean_usize_dec_lt(v_i_3784_, v_sz_3783_);
if (v___x_3791_ == 0)
{
uint8_t v_tag_3792_; 
lean_dec_ref(v_motive_3782_);
lean_dec(v_tail_3780_);
v_tag_3792_ = 0;
struct lean_results_1 _res = {v_bs_3785_, v_tag_3792_};
return _res;
}
else
{
lean_object* v___x_3793_; lean_object* v___x_3794_; uint8_t v___x_3795_; uint8_t v___x_3796_; lean_object* v_xs_3797_; lean_object* v_v_3798_; lean_object* v_bs_x27_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___f_3806_; lean_object* v___y_3807_; uint8_t v___y_3808_; 
v___x_3793_ = lean_unsigned_to_nat(0u);
v___x_3794_ = lean_unsigned_to_nat(1u);
v___x_3795_ = 0;
v___x_3796_ = 1;
v_xs_3797_ = lean_ensure_exclusive_array(v_bs_3785_);
v_v_3798_ = lean_array_uget_borrowed(v_xs_3797_, v_i_3784_);
v_bs_x27_3799_ = lean_array_uset_exclusive_no_dec(v_xs_3797_, v_i_3784_, v___x_3793_);
v___x_3800_ = lean_usize_to_nat(v_i_3784_);
lean_inc(v_tail_3780_);
lean_inc(v_v_3798_);
v___x_3801_ = l_Lean_mkConst(v_v_3798_, v_tail_3780_);
v___x_3802_ = l_Lean_mkAppN(v___x_3801_, v_params_3781_);
v___x_3803_ = lean_box(v___x_3795_);
v___x_3804_ = lean_box(v___x_3791_);
v___x_3805_ = lean_box(v___x_3796_);
lean_inc_ref(v_motive_3782_);
lean_inc_ref(v___x_3802_);
v___f_3806_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed), 18, 9);
lean_closure_set(v___f_3806_, 0, v___x_3793_);
lean_closure_set(v___f_3806_, 1, v_v_3798_);
lean_closure_set(v___f_3806_, 2, v___x_3800_);
lean_closure_set(v___f_3806_, 3, v___x_3794_);
lean_closure_set(v___f_3806_, 4, v___x_3802_);
lean_closure_set(v___f_3806_, 5, v_motive_3782_);
lean_closure_set(v___f_3806_, 6, v___x_3803_);
lean_closure_set(v___f_3806_, 7, v___x_3804_);
lean_closure_set(v___f_3806_, 8, v___x_3805_);
{
struct lean_results_1 _res = l_Lean_Meta_withSharedCtorIndices___redArg(v___x_3802_, v___f_3806_, v___y_3786_, v___y_3787_, v___y_3788_, v___y_3789_);
v___y_3807_ = _res.v0;
v___y_3808_ = _res.v1;
}
if (v___y_3808_ == 0)
{
size_t v___x_3809_; size_t v___x_3810_; lean_object* v___x_3811_; 
v___x_3809_ = ((size_t)1ULL);
v___x_3810_ = lean_usize_add(v_i_3784_, v___x_3809_);
v___x_3811_ = lean_array_uset(v_bs_x27_3799_, v_i_3784_, v___y_3807_);
v_i_3784_ = v___x_3810_;
v_bs_3785_ = v___x_3811_;
goto _start;
}
else
{
uint8_t v_tag_3814_; 
lean_dec_ref(v_bs_x27_3799_);
lean_dec_ref(v_motive_3782_);
lean_dec(v_tail_3780_);
v_tag_3814_ = 1;
struct lean_results_1 _res = {v___y_3807_, v_tag_3814_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___boxed(lean_object* v_tail_3815_, lean_object* v_params_3816_, lean_object* v_motive_3817_, lean_object* v_sz_3818_, lean_object* v_i_3819_, lean_object* v_bs_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_){
_start:
{
size_t v_sz_boxed_3826_; size_t v_i_boxed_3827_; lean_object* v_res_3828_; 
v_sz_boxed_3826_ = lean_unbox_usize(v_sz_3818_);
lean_dec(v_sz_3818_);
v_i_boxed_3827_ = lean_unbox_usize(v_i_3819_);
lean_dec(v_i_3819_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_3815_, v_params_3816_, v_motive_3817_, v_sz_boxed_3826_, v_i_boxed_3827_, v_bs_3820_, v___y_3821_, v___y_3822_, v___y_3823_, v___y_3824_);
v_res_3828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3828_, 0, _res.v0);
}
lean_dec(v___y_3824_);
lean_dec_ref(v___y_3823_);
lean_dec(v___y_3822_);
lean_dec_ref(v___y_3821_);
lean_dec_ref(v_params_3816_);
return v_res_3828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__6(lean_object* v_ctors_3831_, lean_object* v_tail_3832_, lean_object* v_params_3833_, lean_object* v_numIndices_3834_, lean_object* v___x_3835_, lean_object* v___x_3836_, uint8_t v___x_3837_, uint8_t v___x_3838_, uint8_t v___x_3839_, lean_object* v_is_3840_, lean_object* v___x_3841_, lean_object* v___x_3842_, lean_object* v___x_3843_, lean_object* v___x_3844_, lean_object* v___x_3845_, lean_object* v___x_3846_, lean_object* v_heq_3847_, lean_object* v_val_3848_, lean_object* v___x_3849_, lean_object* v_declName_3850_, lean_object* v_levelParams_3851_, lean_object* v___x_3852_, lean_object* v___x_3853_, lean_object* v_numParams_3854_, lean_object* v___x_3855_, lean_object* v_motive_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_){
_start:
{
lean_object* v___x_3862_; size_t v_sz_3863_; size_t v___x_3864_; lean_object* v___y_3865_; uint8_t v___y_3866_; 
v___x_3862_ = lean_array_mk(v_ctors_3831_);
v_sz_3863_ = lean_array_size(v___x_3862_);
v___x_3864_ = ((size_t)0ULL);
lean_inc_ref(v___x_3862_);
lean_inc_ref(v_motive_3856_);
lean_inc(v_tail_3832_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_3832_, v_params_3833_, v_motive_3856_, v_sz_3863_, v___x_3864_, v___x_3862_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_);
v___y_3865_ = _res.v0;
v___y_3866_ = _res.v1;
}
if (v___y_3866_ == 0)
{
lean_object* v___x_3867_; lean_object* v_fst_3868_; lean_object* v_snd_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___f_3875_; uint8_t v___x_3876_; 
v___x_3867_ = l_Array_unzip___redArg(v___y_3865_);
lean_dec(v___y_3865_);
v_fst_3868_ = lean_ctor_get(v___x_3867_, 0);
lean_inc(v_fst_3868_);
v_snd_3869_ = lean_ctor_get(v___x_3867_, 1);
lean_inc(v_snd_3869_);
lean_dec_ref(v___x_3867_);
v___x_3870_ = lean_box(v___x_3837_);
v___x_3871_ = lean_box(v___x_3838_);
v___x_3872_ = lean_box(v___x_3839_);
v___x_3873_ = lean_box_usize(v_sz_3863_);
v___x_3874_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1));
v___f_3875_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__5___boxed), 35, 29);
lean_closure_set(v___f_3875_, 0, v_numIndices_3834_);
lean_closure_set(v___f_3875_, 1, v___x_3835_);
lean_closure_set(v___f_3875_, 2, v_motive_3856_);
lean_closure_set(v___f_3875_, 3, v___x_3836_);
lean_closure_set(v___f_3875_, 4, v___x_3870_);
lean_closure_set(v___f_3875_, 5, v___x_3871_);
lean_closure_set(v___f_3875_, 6, v___x_3872_);
lean_closure_set(v___f_3875_, 7, v_is_3840_);
lean_closure_set(v___f_3875_, 8, v___x_3841_);
lean_closure_set(v___f_3875_, 9, v___x_3842_);
lean_closure_set(v___f_3875_, 10, v___x_3843_);
lean_closure_set(v___f_3875_, 11, v___x_3844_);
lean_closure_set(v___f_3875_, 12, v_params_3833_);
lean_closure_set(v___f_3875_, 13, v___x_3845_);
lean_closure_set(v___f_3875_, 14, v___x_3846_);
lean_closure_set(v___f_3875_, 15, v_heq_3847_);
lean_closure_set(v___f_3875_, 16, v_val_3848_);
lean_closure_set(v___f_3875_, 17, v_tail_3832_);
lean_closure_set(v___f_3875_, 18, v___x_3873_);
lean_closure_set(v___f_3875_, 19, v___x_3874_);
lean_closure_set(v___f_3875_, 20, v___x_3862_);
lean_closure_set(v___f_3875_, 21, v___x_3849_);
lean_closure_set(v___f_3875_, 22, v_declName_3850_);
lean_closure_set(v___f_3875_, 23, v_levelParams_3851_);
lean_closure_set(v___f_3875_, 24, v___x_3852_);
lean_closure_set(v___f_3875_, 25, v___x_3853_);
lean_closure_set(v___f_3875_, 26, v_numParams_3854_);
lean_closure_set(v___f_3875_, 27, v_snd_3869_);
lean_closure_set(v___f_3875_, 28, v___x_3855_);
v___x_3876_ = 0;
return l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(v_fst_3868_, v___f_3875_, v___x_3876_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_);
}
else
{
uint8_t v_tag_3879_; 
lean_dec_ref(v___x_3862_);
lean_dec_ref(v_motive_3856_);
lean_dec_ref(v___x_3855_);
lean_dec(v_numParams_3854_);
lean_dec(v___x_3853_);
lean_dec(v___x_3852_);
lean_dec(v_levelParams_3851_);
lean_dec(v_declName_3850_);
lean_dec_ref(v___x_3849_);
lean_dec_ref(v_val_3848_);
lean_dec_ref(v_heq_3847_);
lean_dec_ref(v___x_3846_);
lean_dec_ref(v___x_3845_);
lean_dec(v___x_3844_);
lean_dec(v___x_3843_);
lean_dec_ref(v___x_3842_);
lean_dec_ref(v___x_3841_);
lean_dec_ref(v_is_3840_);
lean_dec_ref(v___x_3836_);
lean_dec(v___x_3835_);
lean_dec(v_numIndices_3834_);
lean_dec_ref(v_params_3833_);
lean_dec(v_tail_3832_);
v_tag_3879_ = 1;
struct lean_results_1 _res = {v___y_3865_, v_tag_3879_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6___boxed(lean_object** _args){
lean_object* v_ctors_3880_ = _args[0];
lean_object* v_tail_3881_ = _args[1];
lean_object* v_params_3882_ = _args[2];
lean_object* v_numIndices_3883_ = _args[3];
lean_object* v___x_3884_ = _args[4];
lean_object* v___x_3885_ = _args[5];
lean_object* v___x_3886_ = _args[6];
lean_object* v___x_3887_ = _args[7];
lean_object* v___x_3888_ = _args[8];
lean_object* v_is_3889_ = _args[9];
lean_object* v___x_3890_ = _args[10];
lean_object* v___x_3891_ = _args[11];
lean_object* v___x_3892_ = _args[12];
lean_object* v___x_3893_ = _args[13];
lean_object* v___x_3894_ = _args[14];
lean_object* v___x_3895_ = _args[15];
lean_object* v_heq_3896_ = _args[16];
lean_object* v_val_3897_ = _args[17];
lean_object* v___x_3898_ = _args[18];
lean_object* v_declName_3899_ = _args[19];
lean_object* v_levelParams_3900_ = _args[20];
lean_object* v___x_3901_ = _args[21];
lean_object* v___x_3902_ = _args[22];
lean_object* v_numParams_3903_ = _args[23];
lean_object* v___x_3904_ = _args[24];
lean_object* v_motive_3905_ = _args[25];
lean_object* v___y_3906_ = _args[26];
lean_object* v___y_3907_ = _args[27];
lean_object* v___y_3908_ = _args[28];
lean_object* v___y_3909_ = _args[29];
lean_object* v___y_3910_ = _args[30];
_start:
{
uint8_t v___x_15785__boxed_3911_; uint8_t v___x_15786__boxed_3912_; uint8_t v___x_15787__boxed_3913_; lean_object* v_res_3914_; 
v___x_15785__boxed_3911_ = lean_unbox(v___x_3886_);
v___x_15786__boxed_3912_ = lean_unbox(v___x_3887_);
v___x_15787__boxed_3913_ = lean_unbox(v___x_3888_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__6(v_ctors_3880_, v_tail_3881_, v_params_3882_, v_numIndices_3883_, v___x_3884_, v___x_3885_, v___x_15785__boxed_3911_, v___x_15786__boxed_3912_, v___x_15787__boxed_3913_, v_is_3889_, v___x_3890_, v___x_3891_, v___x_3892_, v___x_3893_, v___x_3894_, v___x_3895_, v_heq_3896_, v_val_3897_, v___x_3898_, v_declName_3899_, v_levelParams_3900_, v___x_3901_, v___x_3902_, v_numParams_3903_, v___x_3904_, v_motive_3905_, v___y_3906_, v___y_3907_, v___y_3908_, v___y_3909_);
v_res_3914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3914_, 0, _res.v0);
}
lean_dec(v___y_3909_);
lean_dec_ref(v___y_3908_);
lean_dec(v___y_3907_);
lean_dec_ref(v___y_3906_);
return v_res_3914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__7(lean_object* v___x_3915_, lean_object* v___x_3916_, lean_object* v_is_3917_, lean_object* v_head_3918_, lean_object* v_ctors_3919_, lean_object* v_tail_3920_, lean_object* v_params_3921_, lean_object* v_numIndices_3922_, lean_object* v___x_3923_, lean_object* v___x_3924_, lean_object* v___x_3925_, lean_object* v___x_3926_, lean_object* v___x_3927_, lean_object* v_val_3928_, lean_object* v___x_3929_, lean_object* v_declName_3930_, lean_object* v_levelParams_3931_, lean_object* v___x_3932_, lean_object* v_numParams_3933_, lean_object* v___x_3934_, lean_object* v_heq_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_){
_start:
{
lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; uint8_t v___x_3948_; uint8_t v___x_3949_; uint8_t v___x_3950_; lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___f_3954_; lean_object* v___y_3955_; uint8_t v___y_3956_; 
v___x_3941_ = lean_unsigned_to_nat(3u);
v___x_3942_ = lean_mk_empty_array_with_capacity(v___x_3941_);
lean_inc_ref(v___x_3915_);
v___x_3943_ = lean_array_push(v___x_3942_, v___x_3915_);
lean_inc_ref(v___x_3916_);
v___x_3944_ = lean_array_push(v___x_3943_, v___x_3916_);
lean_inc_ref(v_heq_3935_);
v___x_3945_ = lean_array_push(v___x_3944_, v_heq_3935_);
lean_inc_ref(v_is_3917_);
v___x_3946_ = l_Array_append___redArg(v_is_3917_, v___x_3945_);
lean_dec_ref(v___x_3945_);
v___x_3947_ = l_Lean_mkSort(v_head_3918_);
v___x_3948_ = 0;
v___x_3949_ = 1;
v___x_3950_ = 1;
v___x_3951_ = lean_box(v___x_3948_);
v___x_3952_ = lean_box(v___x_3949_);
v___x_3953_ = lean_box(v___x_3950_);
lean_inc_ref(v___x_3946_);
v___f_3954_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__6___boxed), 31, 25);
lean_closure_set(v___f_3954_, 0, v_ctors_3919_);
lean_closure_set(v___f_3954_, 1, v_tail_3920_);
lean_closure_set(v___f_3954_, 2, v_params_3921_);
lean_closure_set(v___f_3954_, 3, v_numIndices_3922_);
lean_closure_set(v___f_3954_, 4, v___x_3923_);
lean_closure_set(v___f_3954_, 5, v___x_3946_);
lean_closure_set(v___f_3954_, 6, v___x_3951_);
lean_closure_set(v___f_3954_, 7, v___x_3952_);
lean_closure_set(v___f_3954_, 8, v___x_3953_);
lean_closure_set(v___f_3954_, 9, v_is_3917_);
lean_closure_set(v___f_3954_, 10, v___x_3916_);
lean_closure_set(v___f_3954_, 11, v___x_3915_);
lean_closure_set(v___f_3954_, 12, v___x_3924_);
lean_closure_set(v___f_3954_, 13, v___x_3925_);
lean_closure_set(v___f_3954_, 14, v___x_3926_);
lean_closure_set(v___f_3954_, 15, v___x_3927_);
lean_closure_set(v___f_3954_, 16, v_heq_3935_);
lean_closure_set(v___f_3954_, 17, v_val_3928_);
lean_closure_set(v___f_3954_, 18, v___x_3929_);
lean_closure_set(v___f_3954_, 19, v_declName_3930_);
lean_closure_set(v___f_3954_, 20, v_levelParams_3931_);
lean_closure_set(v___f_3954_, 21, v___x_3941_);
lean_closure_set(v___f_3954_, 22, v___x_3932_);
lean_closure_set(v___f_3954_, 23, v_numParams_3933_);
lean_closure_set(v___f_3954_, 24, v___x_3934_);
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_3946_, v___x_3947_, v___x_3948_, v___x_3949_, v___x_3949_, v___x_3950_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_);
v___y_3955_ = _res.v0;
v___y_3956_ = _res.v1;
}
lean_dec_ref(v___x_3946_);
if (v___y_3956_ == 0)
{
lean_object* v___x_3957_; uint8_t v___x_3958_; 
v___x_3957_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1));
v___x_3958_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v___x_3957_, v___x_3950_, v___y_3955_, v___f_3954_, v___x_3958_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_);
}
else
{
uint8_t v_tag_3961_; 
lean_dec_ref(v___f_3954_);
v_tag_3961_ = 1;
struct lean_results_1 _res = {v___y_3955_, v_tag_3961_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7___boxed(lean_object** _args){
lean_object* v___x_3962_ = _args[0];
lean_object* v___x_3963_ = _args[1];
lean_object* v_is_3964_ = _args[2];
lean_object* v_head_3965_ = _args[3];
lean_object* v_ctors_3966_ = _args[4];
lean_object* v_tail_3967_ = _args[5];
lean_object* v_params_3968_ = _args[6];
lean_object* v_numIndices_3969_ = _args[7];
lean_object* v___x_3970_ = _args[8];
lean_object* v___x_3971_ = _args[9];
lean_object* v___x_3972_ = _args[10];
lean_object* v___x_3973_ = _args[11];
lean_object* v___x_3974_ = _args[12];
lean_object* v_val_3975_ = _args[13];
lean_object* v___x_3976_ = _args[14];
lean_object* v_declName_3977_ = _args[15];
lean_object* v_levelParams_3978_ = _args[16];
lean_object* v___x_3979_ = _args[17];
lean_object* v_numParams_3980_ = _args[18];
lean_object* v___x_3981_ = _args[19];
lean_object* v_heq_3982_ = _args[20];
lean_object* v___y_3983_ = _args[21];
lean_object* v___y_3984_ = _args[22];
lean_object* v___y_3985_ = _args[23];
lean_object* v___y_3986_ = _args[24];
lean_object* v___y_3987_ = _args[25];
_start:
{
lean_object* v_res_3988_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__7(v___x_3962_, v___x_3963_, v_is_3964_, v_head_3965_, v_ctors_3966_, v_tail_3967_, v_params_3968_, v_numIndices_3969_, v___x_3970_, v___x_3971_, v___x_3972_, v___x_3973_, v___x_3974_, v_val_3975_, v___x_3976_, v_declName_3977_, v_levelParams_3978_, v___x_3979_, v_numParams_3980_, v___x_3981_, v_heq_3982_, v___y_3983_, v___y_3984_, v___y_3985_, v___y_3986_);
v_res_3988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3988_, 0, _res.v0);
}
lean_dec(v___y_3986_);
lean_dec_ref(v___y_3985_);
lean_dec(v___y_3984_);
lean_dec_ref(v___y_3983_);
return v_res_3988_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__8(lean_object* v___x_3989_, lean_object* v_x1_3990_, lean_object* v_indName_3991_, lean_object* v_tail_3992_, lean_object* v_params_3993_, lean_object* v_is_3994_, lean_object* v___x_3995_, lean_object* v_head_3996_, lean_object* v_ctors_3997_, lean_object* v_numIndices_3998_, lean_object* v___x_3999_, lean_object* v___x_4000_, lean_object* v_val_4001_, lean_object* v_declName_4002_, lean_object* v_levelParams_4003_, lean_object* v_numParams_4004_, lean_object* v___x_4005_, lean_object* v_x2_4006_, lean_object* v_x_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_){
_start:
{
lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___f_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___y_4027_; uint8_t v___y_4028_; 
v___x_4013_ = lean_unsigned_to_nat(0u);
v___x_4014_ = lean_array_get_borrowed(v___x_3989_, v_x1_3990_, v___x_4013_);
v___x_4015_ = lean_array_get_borrowed(v___x_3989_, v_x2_4006_, v___x_4013_);
v___x_4016_ = l_Lean_mkCtorIdxName(v_indName_3991_);
lean_inc(v_tail_3992_);
v___x_4017_ = l_Lean_mkConst(v___x_4016_, v_tail_3992_);
lean_inc_ref(v_params_3993_);
v___x_4018_ = l_Array_append___redArg(v_params_3993_, v_is_3994_);
v___x_4019_ = lean_mk_empty_array_with_capacity(v___x_3995_);
lean_inc_n(v___x_4014_, 2);
lean_inc_ref_n(v___x_4019_, 2);
v___x_4020_ = lean_array_push(v___x_4019_, v___x_4014_);
lean_inc_ref(v___x_4018_);
v___x_4021_ = l_Array_append___redArg(v___x_4018_, v___x_4020_);
lean_inc_ref(v___x_4017_);
v___x_4022_ = l_Lean_mkAppN(v___x_4017_, v___x_4021_);
lean_dec_ref(v___x_4021_);
lean_inc_n(v___x_4015_, 2);
v___x_4023_ = lean_array_push(v___x_4019_, v___x_4015_);
lean_inc_ref(v___x_4023_);
v___f_4024_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__7___boxed), 26, 20);
lean_closure_set(v___f_4024_, 0, v___x_4014_);
lean_closure_set(v___f_4024_, 1, v___x_4015_);
lean_closure_set(v___f_4024_, 2, v_is_3994_);
lean_closure_set(v___f_4024_, 3, v_head_3996_);
lean_closure_set(v___f_4024_, 4, v_ctors_3997_);
lean_closure_set(v___f_4024_, 5, v_tail_3992_);
lean_closure_set(v___f_4024_, 6, v_params_3993_);
lean_closure_set(v___f_4024_, 7, v_numIndices_3998_);
lean_closure_set(v___f_4024_, 8, v___x_3995_);
lean_closure_set(v___f_4024_, 9, v___x_3999_);
lean_closure_set(v___f_4024_, 10, v___x_4000_);
lean_closure_set(v___f_4024_, 11, v___x_4020_);
lean_closure_set(v___f_4024_, 12, v___x_4023_);
lean_closure_set(v___f_4024_, 13, v_val_4001_);
lean_closure_set(v___f_4024_, 14, v___x_4019_);
lean_closure_set(v___f_4024_, 15, v_declName_4002_);
lean_closure_set(v___f_4024_, 16, v_levelParams_4003_);
lean_closure_set(v___f_4024_, 17, v___x_4013_);
lean_closure_set(v___f_4024_, 18, v_numParams_4004_);
lean_closure_set(v___f_4024_, 19, v___x_4005_);
v___x_4025_ = l_Array_append___redArg(v___x_4018_, v___x_4023_);
lean_dec_ref(v___x_4023_);
v___x_4026_ = l_Lean_mkAppN(v___x_4017_, v___x_4025_);
lean_dec_ref(v___x_4025_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_4022_, v___x_4026_, v___y_4008_, v___y_4009_, v___y_4010_, v___y_4011_);
v___y_4027_ = _res.v0;
v___y_4028_ = _res.v1;
}
if (v___y_4028_ == 0)
{
lean_object* v___x_4029_; 
v___x_4029_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_4029_, v___y_4027_, v___f_4024_, v___y_4008_, v___y_4009_, v___y_4010_, v___y_4011_);
}
else
{
uint8_t v_tag_4032_; 
lean_dec_ref(v___f_4024_);
v_tag_4032_ = 1;
struct lean_results_1 _res = {v___y_4027_, v_tag_4032_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8___boxed(lean_object** _args){
lean_object* v___x_4033_ = _args[0];
lean_object* v_x1_4034_ = _args[1];
lean_object* v_indName_4035_ = _args[2];
lean_object* v_tail_4036_ = _args[3];
lean_object* v_params_4037_ = _args[4];
lean_object* v_is_4038_ = _args[5];
lean_object* v___x_4039_ = _args[6];
lean_object* v_head_4040_ = _args[7];
lean_object* v_ctors_4041_ = _args[8];
lean_object* v_numIndices_4042_ = _args[9];
lean_object* v___x_4043_ = _args[10];
lean_object* v___x_4044_ = _args[11];
lean_object* v_val_4045_ = _args[12];
lean_object* v_declName_4046_ = _args[13];
lean_object* v_levelParams_4047_ = _args[14];
lean_object* v_numParams_4048_ = _args[15];
lean_object* v___x_4049_ = _args[16];
lean_object* v_x2_4050_ = _args[17];
lean_object* v_x_4051_ = _args[18];
lean_object* v___y_4052_ = _args[19];
lean_object* v___y_4053_ = _args[20];
lean_object* v___y_4054_ = _args[21];
lean_object* v___y_4055_ = _args[22];
lean_object* v___y_4056_ = _args[23];
_start:
{
lean_object* v_res_4057_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__8(v___x_4033_, v_x1_4034_, v_indName_4035_, v_tail_4036_, v_params_4037_, v_is_4038_, v___x_4039_, v_head_4040_, v_ctors_4041_, v_numIndices_4042_, v___x_4043_, v___x_4044_, v_val_4045_, v_declName_4046_, v_levelParams_4047_, v_numParams_4048_, v___x_4049_, v_x2_4050_, v_x_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_);
v_res_4057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4057_, 0, _res.v0);
}
lean_dec(v___y_4055_);
lean_dec_ref(v___y_4054_);
lean_dec(v___y_4053_);
lean_dec_ref(v___y_4052_);
lean_dec_ref(v_x_4051_);
lean_dec_ref(v_x2_4050_);
lean_dec_ref(v_x1_4034_);
lean_dec_ref(v___x_4033_);
return v_res_4057_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__9(lean_object* v___x_4058_, lean_object* v_indName_4059_, lean_object* v_tail_4060_, lean_object* v_params_4061_, lean_object* v_is_4062_, lean_object* v___x_4063_, lean_object* v_head_4064_, lean_object* v_ctors_4065_, lean_object* v_numIndices_4066_, lean_object* v___x_4067_, lean_object* v___x_4068_, lean_object* v_val_4069_, lean_object* v_declName_4070_, lean_object* v_levelParams_4071_, lean_object* v_numParams_4072_, lean_object* v___x_4073_, lean_object* v_t_4074_, lean_object* v___x_4075_, lean_object* v_x1_4076_, lean_object* v_x_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_){
_start:
{
lean_object* v___f_4083_; uint8_t v___x_4084_; 
v___f_4083_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__8___boxed), 24, 17);
lean_closure_set(v___f_4083_, 0, v___x_4058_);
lean_closure_set(v___f_4083_, 1, v_x1_4076_);
lean_closure_set(v___f_4083_, 2, v_indName_4059_);
lean_closure_set(v___f_4083_, 3, v_tail_4060_);
lean_closure_set(v___f_4083_, 4, v_params_4061_);
lean_closure_set(v___f_4083_, 5, v_is_4062_);
lean_closure_set(v___f_4083_, 6, v___x_4063_);
lean_closure_set(v___f_4083_, 7, v_head_4064_);
lean_closure_set(v___f_4083_, 8, v_ctors_4065_);
lean_closure_set(v___f_4083_, 9, v_numIndices_4066_);
lean_closure_set(v___f_4083_, 10, v___x_4067_);
lean_closure_set(v___f_4083_, 11, v___x_4068_);
lean_closure_set(v___f_4083_, 12, v_val_4069_);
lean_closure_set(v___f_4083_, 13, v_declName_4070_);
lean_closure_set(v___f_4083_, 14, v_levelParams_4071_);
lean_closure_set(v___f_4083_, 15, v_numParams_4072_);
lean_closure_set(v___f_4083_, 16, v___x_4073_);
v___x_4084_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_4074_, v___x_4075_, v___f_4083_, v___x_4084_, v___x_4084_, v___y_4078_, v___y_4079_, v___y_4080_, v___y_4081_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9___boxed(lean_object** _args){
lean_object* v___x_4087_ = _args[0];
lean_object* v_indName_4088_ = _args[1];
lean_object* v_tail_4089_ = _args[2];
lean_object* v_params_4090_ = _args[3];
lean_object* v_is_4091_ = _args[4];
lean_object* v___x_4092_ = _args[5];
lean_object* v_head_4093_ = _args[6];
lean_object* v_ctors_4094_ = _args[7];
lean_object* v_numIndices_4095_ = _args[8];
lean_object* v___x_4096_ = _args[9];
lean_object* v___x_4097_ = _args[10];
lean_object* v_val_4098_ = _args[11];
lean_object* v_declName_4099_ = _args[12];
lean_object* v_levelParams_4100_ = _args[13];
lean_object* v_numParams_4101_ = _args[14];
lean_object* v___x_4102_ = _args[15];
lean_object* v_t_4103_ = _args[16];
lean_object* v___x_4104_ = _args[17];
lean_object* v_x1_4105_ = _args[18];
lean_object* v_x_4106_ = _args[19];
lean_object* v___y_4107_ = _args[20];
lean_object* v___y_4108_ = _args[21];
lean_object* v___y_4109_ = _args[22];
lean_object* v___y_4110_ = _args[23];
lean_object* v___y_4111_ = _args[24];
_start:
{
lean_object* v_res_4112_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__9(v___x_4087_, v_indName_4088_, v_tail_4089_, v_params_4090_, v_is_4091_, v___x_4092_, v_head_4093_, v_ctors_4094_, v_numIndices_4095_, v___x_4096_, v___x_4097_, v_val_4098_, v_declName_4099_, v_levelParams_4100_, v_numParams_4101_, v___x_4102_, v_t_4103_, v___x_4104_, v_x1_4105_, v_x_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_);
v_res_4112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4112_, 0, _res.v0);
}
lean_dec(v___y_4110_);
lean_dec_ref(v___y_4109_);
lean_dec(v___y_4108_);
lean_dec_ref(v___y_4107_);
lean_dec_ref(v_x_4106_);
return v_res_4112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__10(lean_object* v___x_4113_, lean_object* v_indName_4114_, lean_object* v_tail_4115_, lean_object* v_params_4116_, lean_object* v_head_4117_, lean_object* v_ctors_4118_, lean_object* v_numIndices_4119_, lean_object* v___x_4120_, lean_object* v___x_4121_, lean_object* v_val_4122_, lean_object* v_declName_4123_, lean_object* v_levelParams_4124_, lean_object* v_numParams_4125_, lean_object* v___x_4126_, lean_object* v_is_4127_, lean_object* v_t_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_){
_start:
{
lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___f_4136_; uint8_t v___x_4137_; 
v___x_4134_ = lean_unsigned_to_nat(1u);
v___x_4135_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0));
lean_inc_ref(v_t_4128_);
v___f_4136_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__9___boxed), 25, 18);
lean_closure_set(v___f_4136_, 0, v___x_4113_);
lean_closure_set(v___f_4136_, 1, v_indName_4114_);
lean_closure_set(v___f_4136_, 2, v_tail_4115_);
lean_closure_set(v___f_4136_, 3, v_params_4116_);
lean_closure_set(v___f_4136_, 4, v_is_4127_);
lean_closure_set(v___f_4136_, 5, v___x_4134_);
lean_closure_set(v___f_4136_, 6, v_head_4117_);
lean_closure_set(v___f_4136_, 7, v_ctors_4118_);
lean_closure_set(v___f_4136_, 8, v_numIndices_4119_);
lean_closure_set(v___f_4136_, 9, v___x_4120_);
lean_closure_set(v___f_4136_, 10, v___x_4121_);
lean_closure_set(v___f_4136_, 11, v_val_4122_);
lean_closure_set(v___f_4136_, 12, v_declName_4123_);
lean_closure_set(v___f_4136_, 13, v_levelParams_4124_);
lean_closure_set(v___f_4136_, 14, v_numParams_4125_);
lean_closure_set(v___f_4136_, 15, v___x_4126_);
lean_closure_set(v___f_4136_, 16, v_t_4128_);
lean_closure_set(v___f_4136_, 17, v___x_4135_);
v___x_4137_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_4128_, v___x_4135_, v___f_4136_, v___x_4137_, v___x_4137_, v___y_4129_, v___y_4130_, v___y_4131_, v___y_4132_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10___boxed(lean_object** _args){
lean_object* v___x_4140_ = _args[0];
lean_object* v_indName_4141_ = _args[1];
lean_object* v_tail_4142_ = _args[2];
lean_object* v_params_4143_ = _args[3];
lean_object* v_head_4144_ = _args[4];
lean_object* v_ctors_4145_ = _args[5];
lean_object* v_numIndices_4146_ = _args[6];
lean_object* v___x_4147_ = _args[7];
lean_object* v___x_4148_ = _args[8];
lean_object* v_val_4149_ = _args[9];
lean_object* v_declName_4150_ = _args[10];
lean_object* v_levelParams_4151_ = _args[11];
lean_object* v_numParams_4152_ = _args[12];
lean_object* v___x_4153_ = _args[13];
lean_object* v_is_4154_ = _args[14];
lean_object* v_t_4155_ = _args[15];
lean_object* v___y_4156_ = _args[16];
lean_object* v___y_4157_ = _args[17];
lean_object* v___y_4158_ = _args[18];
lean_object* v___y_4159_ = _args[19];
lean_object* v___y_4160_ = _args[20];
_start:
{
lean_object* v_res_4161_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__10(v___x_4140_, v_indName_4141_, v_tail_4142_, v_params_4143_, v_head_4144_, v_ctors_4145_, v_numIndices_4146_, v___x_4147_, v___x_4148_, v_val_4149_, v_declName_4150_, v_levelParams_4151_, v_numParams_4152_, v___x_4153_, v_is_4154_, v_t_4155_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_);
v_res_4161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4161_, 0, _res.v0);
}
lean_dec(v___y_4159_);
lean_dec_ref(v___y_4158_);
lean_dec(v___y_4157_);
lean_dec_ref(v___y_4156_);
return v_res_4161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor___lam__11(lean_object* v___x_4162_, lean_object* v_indName_4163_, lean_object* v_tail_4164_, lean_object* v_head_4165_, lean_object* v_ctors_4166_, lean_object* v_numIndices_4167_, lean_object* v___x_4168_, lean_object* v___x_4169_, lean_object* v_val_4170_, lean_object* v_declName_4171_, lean_object* v_levelParams_4172_, lean_object* v_numParams_4173_, lean_object* v_params_4174_, lean_object* v_t_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_){
_start:
{
lean_object* v___x_4181_; lean_object* v___f_4182_; lean_object* v___x_4183_; uint8_t v___x_4184_; 
v___x_4181_ = l_Lean_Expr_bindingBody_x21(v_t_4175_);
lean_inc_ref(v___x_4181_);
lean_inc(v_numIndices_4167_);
v___f_4182_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__10___boxed), 21, 14);
lean_closure_set(v___f_4182_, 0, v___x_4162_);
lean_closure_set(v___f_4182_, 1, v_indName_4163_);
lean_closure_set(v___f_4182_, 2, v_tail_4164_);
lean_closure_set(v___f_4182_, 3, v_params_4174_);
lean_closure_set(v___f_4182_, 4, v_head_4165_);
lean_closure_set(v___f_4182_, 5, v_ctors_4166_);
lean_closure_set(v___f_4182_, 6, v_numIndices_4167_);
lean_closure_set(v___f_4182_, 7, v___x_4168_);
lean_closure_set(v___f_4182_, 8, v___x_4169_);
lean_closure_set(v___f_4182_, 9, v_val_4170_);
lean_closure_set(v___f_4182_, 10, v_declName_4171_);
lean_closure_set(v___f_4182_, 11, v_levelParams_4172_);
lean_closure_set(v___f_4182_, 12, v_numParams_4173_);
lean_closure_set(v___f_4182_, 13, v___x_4181_);
v___x_4183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4183_, 0, v_numIndices_4167_);
v___x_4184_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_4181_, v___x_4183_, v___f_4182_, v___x_4184_, v___x_4184_, v___y_4176_, v___y_4177_, v___y_4178_, v___y_4179_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11___boxed(lean_object** _args){
lean_object* v___x_4187_ = _args[0];
lean_object* v_indName_4188_ = _args[1];
lean_object* v_tail_4189_ = _args[2];
lean_object* v_head_4190_ = _args[3];
lean_object* v_ctors_4191_ = _args[4];
lean_object* v_numIndices_4192_ = _args[5];
lean_object* v___x_4193_ = _args[6];
lean_object* v___x_4194_ = _args[7];
lean_object* v_val_4195_ = _args[8];
lean_object* v_declName_4196_ = _args[9];
lean_object* v_levelParams_4197_ = _args[10];
lean_object* v_numParams_4198_ = _args[11];
lean_object* v_params_4199_ = _args[12];
lean_object* v_t_4200_ = _args[13];
lean_object* v___y_4201_ = _args[14];
lean_object* v___y_4202_ = _args[15];
lean_object* v___y_4203_ = _args[16];
lean_object* v___y_4204_ = _args[17];
lean_object* v___y_4205_ = _args[18];
_start:
{
lean_object* v_res_4206_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor___lam__11(v___x_4187_, v_indName_4188_, v_tail_4189_, v_head_4190_, v_ctors_4191_, v_numIndices_4192_, v___x_4193_, v___x_4194_, v_val_4195_, v_declName_4196_, v_levelParams_4197_, v_numParams_4198_, v_params_4199_, v_t_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_);
v_res_4206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4206_, 0, _res.v0);
}
lean_dec(v___y_4204_);
lean_dec_ref(v___y_4203_);
lean_dec(v___y_4202_);
lean_dec_ref(v___y_4201_);
lean_dec_ref(v_t_4200_);
return v_res_4206_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___closed__3(void){
_start:
{
lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; lean_object* v___x_4216_; 
v___x_4211_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__2));
v___x_4212_ = lean_unsigned_to_nat(58u);
v___x_4213_ = lean_unsigned_to_nat(142u);
v___x_4214_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__2));
v___x_4215_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_4216_ = l_mkPanicMessageWithDecl(v___x_4215_, v___x_4214_, v___x_4213_, v___x_4212_, v___x_4211_);
return v___x_4216_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___closed__4(void){
_start:
{
lean_object* v___x_4217_; lean_object* v___x_4218_; lean_object* v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; 
v___x_4217_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__4));
v___x_4218_ = lean_unsigned_to_nat(60u);
v___x_4219_ = lean_unsigned_to_nat(136u);
v___x_4220_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__2));
v___x_4221_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_4222_ = l_mkPanicMessageWithDecl(v___x_4221_, v___x_4220_, v___x_4219_, v___x_4218_, v___x_4217_);
return v___x_4222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCasesOnSameCtor(lean_object* v_declName_4223_, lean_object* v_indName_4224_, lean_object* v_a_4225_, lean_object* v_a_4226_, lean_object* v_a_4227_, lean_object* v_a_4228_){
_start:
{
lean_object* v___x_4230_; lean_object* v___y_4231_; uint8_t v___y_4232_; 
v___x_4230_ = l_Lean_instInhabitedExpr;
lean_inc(v_indName_4224_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_indName_4224_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
v___y_4231_ = _res.v0;
v___y_4232_ = _res.v1;
}
if (v___y_4232_ == 0)
{
if (lean_obj_tag(v___y_4231_) == 5)
{
lean_object* v_val_4233_; lean_object* v___x_4235_; uint8_t v_isShared_4236_; uint8_t v_isSharedCheck_4264_; 
v_val_4233_ = lean_ctor_get(v___y_4231_, 0);
v_isSharedCheck_4264_ = !lean_is_exclusive(v___y_4231_);
if (v_isSharedCheck_4264_ == 0)
{
v___x_4235_ = v___y_4231_;
v_isShared_4236_ = v_isSharedCheck_4264_;
goto v_resetjp_4234_;
}
else
{
lean_inc(v_val_4233_);
lean_dec(v___y_4231_);
v___x_4235_ = lean_box(0);
v_isShared_4236_ = v_isSharedCheck_4264_;
goto v_resetjp_4234_;
}
v_resetjp_4234_:
{
lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___y_4239_; uint8_t v___y_4240_; 
v___x_4237_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__1));
lean_inc(v_declName_4223_);
v___x_4238_ = l_Lean_Name_append(v_declName_4223_, v___x_4237_);
lean_inc(v_indName_4224_);
lean_inc(v___x_4238_);
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtorHet(v___x_4238_, v_indName_4224_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
v___y_4239_ = _res.v0;
v___y_4240_ = _res.v1;
}
if (v___y_4240_ == 0)
{
lean_object* v___x_4241_; lean_object* v___y_4242_; uint8_t v___y_4243_; 
lean_dec(v___y_4239_);
lean_inc(v_indName_4224_);
v___x_4241_ = l_Lean_mkCasesOnName(v_indName_4224_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v___x_4241_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
v___y_4242_ = _res.v0;
v___y_4243_ = _res.v1;
}
if (v___y_4243_ == 0)
{
lean_object* v_levelParams_4244_; lean_object* v_type_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; 
v_levelParams_4244_ = lean_ctor_get(v___y_4242_, 1);
lean_inc_n(v_levelParams_4244_, 2);
v_type_4245_ = lean_ctor_get(v___y_4242_, 2);
lean_inc_ref(v_type_4245_);
lean_dec(v___y_4242_);
v___x_4246_ = lean_box(0);
v___x_4247_ = l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(v_levelParams_4244_, v___x_4246_);
if (lean_obj_tag(v___x_4247_) == 1)
{
lean_object* v_head_4248_; lean_object* v_tail_4249_; lean_object* v_numParams_4250_; lean_object* v_numIndices_4251_; lean_object* v_ctors_4252_; lean_object* v___f_4253_; lean_object* v___x_4255_; 
v_head_4248_ = lean_ctor_get(v___x_4247_, 0);
lean_inc(v_head_4248_);
v_tail_4249_ = lean_ctor_get(v___x_4247_, 1);
lean_inc(v_tail_4249_);
v_numParams_4250_ = lean_ctor_get(v_val_4233_, 1);
lean_inc_n(v_numParams_4250_, 2);
v_numIndices_4251_ = lean_ctor_get(v_val_4233_, 2);
lean_inc(v_numIndices_4251_);
v_ctors_4252_ = lean_ctor_get(v_val_4233_, 4);
lean_inc(v_ctors_4252_);
v___f_4253_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__11___boxed), 19, 12);
lean_closure_set(v___f_4253_, 0, v___x_4230_);
lean_closure_set(v___f_4253_, 1, v_indName_4224_);
lean_closure_set(v___f_4253_, 2, v_tail_4249_);
lean_closure_set(v___f_4253_, 3, v_head_4248_);
lean_closure_set(v___f_4253_, 4, v_ctors_4252_);
lean_closure_set(v___f_4253_, 5, v_numIndices_4251_);
lean_closure_set(v___f_4253_, 6, v___x_4238_);
lean_closure_set(v___f_4253_, 7, v___x_4247_);
lean_closure_set(v___f_4253_, 8, v_val_4233_);
lean_closure_set(v___f_4253_, 9, v_declName_4223_);
lean_closure_set(v___f_4253_, 10, v_levelParams_4244_);
lean_closure_set(v___f_4253_, 11, v_numParams_4250_);
if (v_isShared_4236_ == 0)
{
lean_ctor_set_tag(v___x_4235_, 1);
lean_ctor_set(v___x_4235_, 0, v_numParams_4250_);
v___x_4255_ = v___x_4235_;
goto v_reusejp_4254_;
}
else
{
lean_object* v_reuseFailAlloc_4259_; 
v_reuseFailAlloc_4259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4259_, 0, v_numParams_4250_);
v___x_4255_ = v_reuseFailAlloc_4259_;
goto v_reusejp_4254_;
}
v_reusejp_4254_:
{
uint8_t v___x_4256_; 
v___x_4256_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_4245_, v___x_4255_, v___f_4253_, v___x_4256_, v___x_4256_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
}
}
else
{
lean_object* v___x_4260_; 
lean_dec(v___x_4247_);
lean_dec_ref(v_type_4245_);
lean_dec(v_levelParams_4244_);
lean_dec(v___x_4238_);
lean_del_object(v___x_4235_);
lean_dec_ref(v_val_4233_);
lean_dec(v_indName_4224_);
lean_dec(v_declName_4223_);
v___x_4260_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___closed__3, &l_Lean_mkCasesOnSameCtor___closed__3_once, _init_l_Lean_mkCasesOnSameCtor___closed__3);
return l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_4260_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
}
}
else
{
uint8_t v_tag_4263_; 
lean_dec(v___x_4238_);
lean_del_object(v___x_4235_);
lean_dec_ref(v_val_4233_);
lean_dec(v_indName_4224_);
lean_dec(v_declName_4223_);
v_tag_4263_ = 1;
struct lean_results_1 _res = {v___y_4242_, v_tag_4263_};
return _res;
}
}
else
{
lean_dec(v___x_4238_);
lean_del_object(v___x_4235_);
lean_dec_ref(v_val_4233_);
lean_dec(v_indName_4224_);
lean_dec(v_declName_4223_);
struct lean_results_1 _res = {v___y_4239_, v___y_4240_};
return _res;
}
}
}
else
{
lean_object* v___x_4265_; 
lean_dec(v___y_4231_);
lean_dec(v_indName_4224_);
lean_dec(v_declName_4223_);
v___x_4265_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___closed__4, &l_Lean_mkCasesOnSameCtor___closed__4_once, _init_l_Lean_mkCasesOnSameCtor___closed__4);
return l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_4265_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_);
}
}
else
{
uint8_t v_tag_4268_; 
lean_dec(v_indName_4224_);
lean_dec(v_declName_4223_);
v_tag_4268_ = 1;
struct lean_results_1 _res = {v___y_4231_, v_tag_4268_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___boxed(lean_object* v_declName_4269_, lean_object* v_indName_4270_, lean_object* v_a_4271_, lean_object* v_a_4272_, lean_object* v_a_4273_, lean_object* v_a_4274_, lean_object* v_a_4275_){
_start:
{
lean_object* v_res_4276_; 
{
struct lean_results_1 _res = l_Lean_mkCasesOnSameCtor(v_declName_4269_, v_indName_4270_, v_a_4271_, v_a_4272_, v_a_4273_, v_a_4274_);
v_res_4276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4276_, 0, _res.v0);
}
lean_dec(v_a_4274_);
lean_dec_ref(v_a_4273_);
lean_dec(v_a_4272_);
lean_dec_ref(v_a_4271_);
return v_res_4276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(lean_object* v_tail_4277_, lean_object* v_params_4278_, lean_object* v_motive_4279_, lean_object* v_as_4280_, size_t v_sz_4281_, size_t v_i_4282_, lean_object* v_bs_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4277_, v_params_4278_, v_motive_4279_, v_sz_4281_, v_i_4282_, v_bs_4283_, v___y_4284_, v___y_4285_, v___y_4286_, v___y_4287_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___boxed(lean_object* v_tail_4291_, lean_object* v_params_4292_, lean_object* v_motive_4293_, lean_object* v_as_4294_, lean_object* v_sz_4295_, lean_object* v_i_4296_, lean_object* v_bs_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_){
_start:
{
size_t v_sz_boxed_4303_; size_t v_i_boxed_4304_; lean_object* v_res_4305_; 
v_sz_boxed_4303_ = lean_unbox_usize(v_sz_4295_);
lean_dec(v_sz_4295_);
v_i_boxed_4304_ = lean_unbox_usize(v_i_4296_);
lean_dec(v_i_4296_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(v_tail_4291_, v_params_4292_, v_motive_4293_, v_as_4294_, v_sz_boxed_4303_, v_i_boxed_4304_, v_bs_4297_, v___y_4298_, v___y_4299_, v___y_4300_, v___y_4301_);
v_res_4305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4305_, 0, _res.v0);
}
lean_dec(v___y_4301_);
lean_dec_ref(v___y_4300_);
lean_dec(v___y_4299_);
lean_dec_ref(v___y_4298_);
lean_dec_ref(v_as_4294_);
lean_dec_ref(v_params_4292_);
return v_res_4305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(lean_object* v_tail_4306_, lean_object* v_params_4307_, lean_object* v_a_4308_, lean_object* v_snd_4309_, lean_object* v_alts_4310_, lean_object* v_as_4311_, size_t v_sz_4312_, size_t v_i_4313_, lean_object* v_bs_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_4306_, v_params_4307_, v_a_4308_, v_snd_4309_, v_alts_4310_, v_sz_4312_, v_i_4313_, v_bs_4314_, v___y_4315_, v___y_4316_, v___y_4317_, v___y_4318_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___boxed(lean_object* v_tail_4322_, lean_object* v_params_4323_, lean_object* v_a_4324_, lean_object* v_snd_4325_, lean_object* v_alts_4326_, lean_object* v_as_4327_, lean_object* v_sz_4328_, lean_object* v_i_4329_, lean_object* v_bs_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_, lean_object* v___y_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_){
_start:
{
size_t v_sz_boxed_4336_; size_t v_i_boxed_4337_; lean_object* v_res_4338_; 
v_sz_boxed_4336_ = lean_unbox_usize(v_sz_4328_);
lean_dec(v_sz_4328_);
v_i_boxed_4337_ = lean_unbox_usize(v_i_4329_);
lean_dec(v_i_4329_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(v_tail_4322_, v_params_4323_, v_a_4324_, v_snd_4325_, v_alts_4326_, v_as_4327_, v_sz_boxed_4336_, v_i_boxed_4337_, v_bs_4330_, v___y_4331_, v___y_4332_, v___y_4333_, v___y_4334_);
v_res_4338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4338_, 0, _res.v0);
}
lean_dec(v___y_4334_);
lean_dec_ref(v___y_4333_);
lean_dec(v___y_4332_);
lean_dec_ref(v___y_4331_);
lean_dec_ref(v_as_4327_);
lean_dec_ref(v_params_4323_);
return v_res_4338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(lean_object* v_matcherName_4339_, lean_object* v_info_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_){
_start:
{
return l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_matcherName_4339_, v_info_4340_, v___y_4342_, v___y_4344_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___boxed(lean_object* v_matcherName_4348_, lean_object* v_info_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_){
_start:
{
lean_object* v_res_4355_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(v_matcherName_4348_, v_info_4349_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_);
v_res_4355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4355_, 0, _res.v0);
}
lean_dec(v___y_4353_);
lean_dec_ref(v___y_4352_);
lean_dec(v___y_4351_);
lean_dec_ref(v___y_4350_);
return v_res_4355_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorElim(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_App(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_SameCtorUtils(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Constructions_CasesOnSameCtor(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_SameCtorUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Constructions_CasesOnSameCtor(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorElim(uint8_t builtin);
lean_object* initialize_Lean_Elab_App(uint8_t builtin);
lean_object* initialize_Lean_Meta_SameCtorUtils(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Constructions_CasesOnSameCtor(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_SameCtorUtils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CasesOnSameCtor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Constructions_CasesOnSameCtor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Constructions_CasesOnSameCtor(builtin);
}
#ifdef __cplusplus
}
#endif
