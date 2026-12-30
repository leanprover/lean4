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
lean_object* l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withNewEqs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withSharedCtorIndices___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
lean_object* l_Lean_Meta_inferArgumentTypesN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_Cases_unifyEqs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_setInlineAttribute(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_compileDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConstructorElimName(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "alt"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2___boxed(lean_object**);
static const lean_string_object l_Lean_mkCasesOnSameCtorHet___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "motive"};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___closed__0 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___lam__3___closed__0_value;
static const lean_ctor_object l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_mkCasesOnSameCtorHet___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 10, 150, 230, 97, 79, 179, 234)}};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5___boxed(lean_object**);
static const lean_ctor_object l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0 = (const lean_object*)&l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` because it is in an imported module"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkCasesOnSameCtor___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkCasesOnSameCtor___lam__3___closed__0;
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1 = (const lean_object*)&l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1_value;
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(lean_object* v_type_19_, lean_object* v_k_20_, uint8_t v_cleanupAnnotations_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___f_27_; uint8_t v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___f_27_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_27_, 0, v_k_20_);
v___x_28_ = 0;
v___x_29_ = lean_box(0);
v___x_30_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_28_, v___x_29_, v_type_19_, v___f_27_, v_cleanupAnnotations_21_, v___x_28_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
if (lean_ptr_tag(v___x_30_) == 0)
{
lean_object* v_a_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_38_; 
v_a_31_ = lean_ctor_get(v___x_30_, 0);
v_isSharedCheck_38_ = !lean_is_exclusive(v___x_30_);
if (v_isSharedCheck_38_ == 0)
{
v___x_33_ = v___x_30_;
v_isShared_34_ = v_isSharedCheck_38_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_a_31_);
lean_dec(v___x_30_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_38_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___x_36_; 
if (v_isShared_34_ == 0)
{
v___x_36_ = v___x_33_;
goto v_reusejp_35_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v_a_31_);
v___x_36_ = v_reuseFailAlloc_37_;
goto v_reusejp_35_;
}
v_reusejp_35_:
{
return v___x_36_;
}
}
}
else
{
lean_object* v_a_39_; lean_object* v___x_41_; uint8_t v_isShared_42_; uint8_t v_isSharedCheck_46_; 
v_a_39_ = lean_ctor_get(v___x_30_, 0);
v_isSharedCheck_46_ = !lean_is_exclusive(v___x_30_);
if (v_isSharedCheck_46_ == 0)
{
v___x_41_ = v___x_30_;
v_isShared_42_ = v_isSharedCheck_46_;
goto v_resetjp_40_;
}
else
{
lean_inc(v_a_39_);
lean_dec(v___x_30_);
v___x_41_ = lean_box(0);
v_isShared_42_ = v_isSharedCheck_46_;
goto v_resetjp_40_;
}
v_resetjp_40_:
{
lean_object* v___x_44_; 
if (v_isShared_42_ == 0)
{
v___x_44_ = v___x_41_;
goto v_reusejp_43_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v_a_39_);
v___x_44_ = v_reuseFailAlloc_45_;
goto v_reusejp_43_;
}
v_reusejp_43_:
{
return v___x_44_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___boxed(lean_object* v_type_47_, lean_object* v_k_48_, lean_object* v_cleanupAnnotations_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_55_; lean_object* v_res_56_; 
v_cleanupAnnotations_boxed_55_ = lean_unbox(v_cleanupAnnotations_49_);
v_res_56_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_type_47_, v_k_48_, v_cleanupAnnotations_boxed_55_, v___y_50_, v___y_51_, v___y_52_, v___y_53_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3(lean_object* v_00_u03b1_57_, lean_object* v_type_58_, lean_object* v_k_59_, uint8_t v_cleanupAnnotations_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_type_58_, v_k_59_, v_cleanupAnnotations_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___boxed(lean_object* v_00_u03b1_67_, lean_object* v_type_68_, lean_object* v_k_69_, lean_object* v_cleanupAnnotations_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_76_; lean_object* v_res_77_; 
v_cleanupAnnotations_boxed_76_ = lean_unbox(v_cleanupAnnotations_70_);
v_res_77_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3(v_00_u03b1_67_, v_type_68_, v_k_69_, v_cleanupAnnotations_boxed_76_, v___y_71_, v___y_72_, v___y_73_, v___y_74_);
lean_dec(v___y_74_);
lean_dec_ref(v___y_73_);
lean_dec(v___y_72_);
lean_dec_ref(v___y_71_);
return v_res_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0(lean_object* v_k_78_, lean_object* v_b_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
lean_object* v___x_85_; 
lean_inc(v___y_83_);
lean_inc_ref(v___y_82_);
lean_inc(v___y_81_);
lean_inc_ref(v___y_80_);
v___x_85_ = lean_apply_6(v_k_78_, v_b_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, lean_box(0));
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0___boxed(lean_object* v_k_86_, lean_object* v_b_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0(v_k_86_, v_b_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(lean_object* v_name_94_, uint8_t v_bi_95_, lean_object* v_type_96_, lean_object* v_k_97_, uint8_t v_kind_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
lean_object* v___f_104_; lean_object* v___x_105_; 
v___f_104_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_104_, 0, v_k_97_);
v___x_105_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_94_, v_bi_95_, v_type_96_, v___f_104_, v_kind_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_);
if (lean_ptr_tag(v___x_105_) == 0)
{
lean_object* v_a_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_113_; 
v_a_106_ = lean_ctor_get(v___x_105_, 0);
v_isSharedCheck_113_ = !lean_is_exclusive(v___x_105_);
if (v_isSharedCheck_113_ == 0)
{
v___x_108_ = v___x_105_;
v_isShared_109_ = v_isSharedCheck_113_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_a_106_);
lean_dec(v___x_105_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_113_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___x_111_; 
if (v_isShared_109_ == 0)
{
v___x_111_ = v___x_108_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_a_106_);
v___x_111_ = v_reuseFailAlloc_112_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
return v___x_111_;
}
}
}
else
{
lean_object* v_a_114_; lean_object* v___x_116_; uint8_t v_isShared_117_; uint8_t v_isSharedCheck_121_; 
v_a_114_ = lean_ctor_get(v___x_105_, 0);
v_isSharedCheck_121_ = !lean_is_exclusive(v___x_105_);
if (v_isSharedCheck_121_ == 0)
{
v___x_116_ = v___x_105_;
v_isShared_117_ = v_isSharedCheck_121_;
goto v_resetjp_115_;
}
else
{
lean_inc(v_a_114_);
lean_dec(v___x_105_);
v___x_116_ = lean_box(0);
v_isShared_117_ = v_isSharedCheck_121_;
goto v_resetjp_115_;
}
v_resetjp_115_:
{
lean_object* v___x_119_; 
if (v_isShared_117_ == 0)
{
v___x_119_ = v___x_116_;
goto v_reusejp_118_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v_a_114_);
v___x_119_ = v_reuseFailAlloc_120_;
goto v_reusejp_118_;
}
v_reusejp_118_:
{
return v___x_119_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg___boxed(lean_object* v_name_122_, lean_object* v_bi_123_, lean_object* v_type_124_, lean_object* v_k_125_, lean_object* v_kind_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
uint8_t v_bi_boxed_132_; uint8_t v_kind_boxed_133_; lean_object* v_res_134_; 
v_bi_boxed_132_ = lean_unbox(v_bi_123_);
v_kind_boxed_133_ = lean_unbox(v_kind_126_);
v_res_134_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_name_122_, v_bi_boxed_132_, v_type_124_, v_k_125_, v_kind_boxed_133_, v___y_127_, v___y_128_, v___y_129_, v___y_130_);
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
return v_res_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8(lean_object* v_00_u03b1_135_, lean_object* v_name_136_, uint8_t v_bi_137_, lean_object* v_type_138_, lean_object* v_k_139_, uint8_t v_kind_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
lean_object* v___x_146_; 
v___x_146_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_name_136_, v_bi_137_, v_type_138_, v_k_139_, v_kind_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
return v___x_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___boxed(lean_object* v_00_u03b1_147_, lean_object* v_name_148_, lean_object* v_bi_149_, lean_object* v_type_150_, lean_object* v_k_151_, lean_object* v_kind_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
uint8_t v_bi_boxed_158_; uint8_t v_kind_boxed_159_; lean_object* v_res_160_; 
v_bi_boxed_158_ = lean_unbox(v_bi_149_);
v_kind_boxed_159_ = lean_unbox(v_kind_152_);
v_res_160_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8(v_00_u03b1_147_, v_name_148_, v_bi_boxed_158_, v_type_150_, v_k_151_, v_kind_boxed_159_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(lean_object* v_type_161_, lean_object* v_maxFVars_x3f_162_, lean_object* v_k_163_, uint8_t v_cleanupAnnotations_164_, uint8_t v_whnfType_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v___f_171_; lean_object* v___x_172_; 
v___f_171_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_171_, 0, v_k_163_);
v___x_172_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_161_, v_maxFVars_x3f_162_, v___f_171_, v_cleanupAnnotations_164_, v_whnfType_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
if (lean_ptr_tag(v___x_172_) == 0)
{
lean_object* v_a_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_180_; 
v_a_173_ = lean_ctor_get(v___x_172_, 0);
v_isSharedCheck_180_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_180_ == 0)
{
v___x_175_ = v___x_172_;
v_isShared_176_ = v_isSharedCheck_180_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_a_173_);
lean_dec(v___x_172_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_180_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
lean_object* v___x_178_; 
if (v_isShared_176_ == 0)
{
v___x_178_ = v___x_175_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v_a_173_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
}
else
{
lean_object* v_a_181_; lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_188_; 
v_a_181_ = lean_ctor_get(v___x_172_, 0);
v_isSharedCheck_188_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_188_ == 0)
{
v___x_183_ = v___x_172_;
v_isShared_184_ = v_isSharedCheck_188_;
goto v_resetjp_182_;
}
else
{
lean_inc(v_a_181_);
lean_dec(v___x_172_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_188_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v___x_186_; 
if (v_isShared_184_ == 0)
{
v___x_186_ = v___x_183_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v_a_181_);
v___x_186_ = v_reuseFailAlloc_187_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
return v___x_186_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___boxed(lean_object* v_type_189_, lean_object* v_maxFVars_x3f_190_, lean_object* v_k_191_, lean_object* v_cleanupAnnotations_192_, lean_object* v_whnfType_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_199_; uint8_t v_whnfType_boxed_200_; lean_object* v_res_201_; 
v_cleanupAnnotations_boxed_199_ = lean_unbox(v_cleanupAnnotations_192_);
v_whnfType_boxed_200_ = lean_unbox(v_whnfType_193_);
v_res_201_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_189_, v_maxFVars_x3f_190_, v_k_191_, v_cleanupAnnotations_boxed_199_, v_whnfType_boxed_200_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
lean_dec(v___y_197_);
lean_dec_ref(v___y_196_);
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9(lean_object* v_00_u03b1_202_, lean_object* v_type_203_, lean_object* v_maxFVars_x3f_204_, lean_object* v_k_205_, uint8_t v_cleanupAnnotations_206_, uint8_t v_whnfType_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_){
_start:
{
lean_object* v___x_213_; 
v___x_213_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_203_, v_maxFVars_x3f_204_, v_k_205_, v_cleanupAnnotations_206_, v_whnfType_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
return v___x_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___boxed(lean_object* v_00_u03b1_214_, lean_object* v_type_215_, lean_object* v_maxFVars_x3f_216_, lean_object* v_k_217_, lean_object* v_cleanupAnnotations_218_, lean_object* v_whnfType_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_225_; uint8_t v_whnfType_boxed_226_; lean_object* v_res_227_; 
v_cleanupAnnotations_boxed_225_ = lean_unbox(v_cleanupAnnotations_218_);
v_whnfType_boxed_226_ = lean_unbox(v_whnfType_219_);
v_res_227_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9(v_00_u03b1_214_, v_type_215_, v_maxFVars_x3f_216_, v_k_217_, v_cleanupAnnotations_boxed_225_, v_whnfType_boxed_226_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(lean_object* v_name_228_, lean_object* v_levelParams_229_, lean_object* v_type_230_, lean_object* v_value_231_, lean_object* v_hints_232_, lean_object* v___y_233_){
_start:
{
lean_object* v___x_235_; uint8_t v___y_237_; lean_object* v_env_245_; uint8_t v___x_246_; 
v___x_235_ = lean_st_ref_get(v___y_233_);
v_env_245_ = lean_ctor_get(v___x_235_, 0);
lean_inc_ref_n(v_env_245_, 2);
lean_dec(v___x_235_);
v___x_246_ = l_Lean_Environment_hasUnsafe(v_env_245_, v_type_230_);
if (v___x_246_ == 0)
{
uint8_t v___x_247_; 
v___x_247_ = l_Lean_Environment_hasUnsafe(v_env_245_, v_value_231_);
if (v___x_247_ == 0)
{
uint8_t v___x_248_; 
v___x_248_ = 1;
v___y_237_ = v___x_248_;
goto v___jp_236_;
}
else
{
goto v___jp_243_;
}
}
else
{
lean_dec_ref(v_env_245_);
goto v___jp_243_;
}
v___jp_236_:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
lean_inc(v_name_228_);
v___x_238_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_238_, 0, v_name_228_);
lean_ctor_set(v___x_238_, 1, v_levelParams_229_);
lean_ctor_set(v___x_238_, 2, v_type_230_);
v___x_239_ = lean_box(0);
v___x_240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_240_, 0, v_name_228_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
v___x_241_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_241_, 0, v___x_238_);
lean_ctor_set(v___x_241_, 1, v_value_231_);
lean_ctor_set(v___x_241_, 2, v_hints_232_);
lean_ctor_set(v___x_241_, 3, v___x_240_);
lean_ctor_set_uint8(v___x_241_, sizeof(void*)*4, v___y_237_);
v___x_242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_242_, 0, v___x_241_);
return v___x_242_;
}
v___jp_243_:
{
uint8_t v___x_244_; 
v___x_244_ = 0;
v___y_237_ = v___x_244_;
goto v___jp_236_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg___boxed(lean_object* v_name_249_, lean_object* v_levelParams_250_, lean_object* v_type_251_, lean_object* v_value_252_, lean_object* v_hints_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_name_249_, v_levelParams_250_, v_type_251_, v_value_252_, v_hints_253_, v___y_254_);
lean_dec(v___y_254_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10(lean_object* v_name_257_, lean_object* v_levelParams_258_, lean_object* v_type_259_, lean_object* v_value_260_, lean_object* v_hints_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v___x_267_; 
v___x_267_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_name_257_, v_levelParams_258_, v_type_259_, v_value_260_, v_hints_261_, v___y_265_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___boxed(lean_object* v_name_268_, lean_object* v_levelParams_269_, lean_object* v_type_270_, lean_object* v_value_271_, lean_object* v_hints_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10(v_name_268_, v_levelParams_269_, v_type_270_, v_value_271_, v_hints_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_);
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
return v_res_278_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0(void){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_279_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg(){
_start:
{
lean_object* v___x_283_; 
v___x_283_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__1);
return v___x_283_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___boxed(lean_object* v___dummy_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg();
return v_res_285_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0(void){
_start:
{
lean_object* v___x_286_; 
v___x_286_ = l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg();
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13(lean_object* v_00_u03b2_287_){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(lean_object* v_msg_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_){
_start:
{
lean_object* v___f_296_; lean_object* v___x_16050__overap_297_; lean_object* v___x_298_; 
v___f_296_ = ((lean_object*)(l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___closed__0));
v___x_16050__overap_297_ = lean_panic_fn_borrowed(v___f_296_, v_msg_290_);
lean_inc(v___y_294_);
lean_inc_ref(v___y_293_);
lean_inc(v___y_292_);
lean_inc_ref(v___y_291_);
v___x_298_ = lean_apply_5(v___x_16050__overap_297_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, lean_box(0));
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___boxed(lean_object* v_msg_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v_msg_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_);
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(lean_object* v_name_306_, lean_object* v_type_307_, lean_object* v_k_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
uint8_t v___x_314_; uint8_t v___x_315_; lean_object* v___x_316_; 
v___x_314_ = 0;
v___x_315_ = 0;
v___x_316_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_name_306_, v___x_314_, v_type_307_, v_k_308_, v___x_315_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___boxed(lean_object* v_name_317_, lean_object* v_type_318_, lean_object* v_k_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_res_325_; 
v_res_325_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_name_317_, v_type_318_, v_k_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1(lean_object* v___x_326_, lean_object* v_ism2_327_, lean_object* v_motive_328_, uint8_t v___x_329_, uint8_t v___x_330_, uint8_t v___x_331_, lean_object* v_a_332_, lean_object* v___f_333_, lean_object* v_zs1_334_, lean_object* v_val_335_, lean_object* v___x_336_, lean_object* v_indName_337_, lean_object* v_v_338_, lean_object* v___x_339_, lean_object* v_params_340_, lean_object* v___x_341_, lean_object* v_h_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_348_ = l_Array_append___redArg(v___x_326_, v_ism2_327_);
v___x_349_ = l_Lean_mkAppN(v_motive_328_, v___x_348_);
lean_dec_ref(v___x_348_);
v___x_350_ = l_Lean_Meta_mkLambdaFVars(v_ism2_327_, v___x_349_, v___x_329_, v___x_330_, v___x_329_, v___x_330_, v___x_331_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
if (lean_ptr_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v___x_352_; 
v_a_351_ = lean_ctor_get(v___x_350_, 0);
lean_inc(v_a_351_);
lean_dec_ref_known(v___x_350_, 1);
v___x_352_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_332_, v___f_333_, v___x_329_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
if (lean_ptr_tag(v___x_352_) == 0)
{
lean_object* v_a_353_; lean_object* v___y_355_; lean_object* v___x_358_; uint8_t v___x_359_; 
v_a_353_ = lean_ctor_get(v___x_352_, 0);
lean_inc(v_a_353_);
lean_dec_ref_known(v___x_352_, 1);
v___x_358_ = l_Lean_InductiveVal_numCtors(v_val_335_);
v___x_359_ = lean_nat_dec_eq(v___x_358_, v___x_336_);
lean_dec(v___x_358_);
if (v___x_359_ == 0)
{
lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
lean_dec(v___x_341_);
v___x_360_ = l_Lean_mkConstructorElimName(v_indName_337_, v_v_338_);
v___x_361_ = l_Lean_mkConst(v___x_360_, v___x_339_);
v___x_362_ = lean_mk_empty_array_with_capacity(v___x_336_);
v___x_363_ = lean_array_push(v___x_362_, v_a_351_);
v___x_364_ = l_Array_append___redArg(v_params_340_, v___x_363_);
lean_dec_ref(v___x_363_);
v___x_365_ = l_Array_append___redArg(v___x_364_, v_ism2_327_);
v___x_366_ = lean_unsigned_to_nat(2u);
v___x_367_ = lean_mk_empty_array_with_capacity(v___x_366_);
lean_inc_ref(v_h_342_);
v___x_368_ = lean_array_push(v___x_367_, v_h_342_);
v___x_369_ = lean_array_push(v___x_368_, v_a_353_);
v___x_370_ = l_Array_append___redArg(v___x_365_, v___x_369_);
lean_dec_ref(v___x_369_);
v___x_371_ = l_Lean_mkAppN(v___x_361_, v___x_370_);
lean_dec_ref(v___x_370_);
v___y_355_ = v___x_371_;
goto v___jp_354_;
}
else
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
lean_dec(v_v_338_);
lean_dec(v_indName_337_);
v___x_372_ = l_Lean_mkConst(v___x_341_, v___x_339_);
v___x_373_ = lean_mk_empty_array_with_capacity(v___x_336_);
lean_inc_ref(v___x_373_);
v___x_374_ = lean_array_push(v___x_373_, v_a_351_);
v___x_375_ = l_Array_append___redArg(v_params_340_, v___x_374_);
lean_dec_ref(v___x_374_);
v___x_376_ = l_Array_append___redArg(v___x_375_, v_ism2_327_);
v___x_377_ = lean_array_push(v___x_373_, v_a_353_);
v___x_378_ = l_Array_append___redArg(v___x_376_, v___x_377_);
lean_dec_ref(v___x_377_);
v___x_379_ = l_Lean_mkAppN(v___x_372_, v___x_378_);
lean_dec_ref(v___x_378_);
v___y_355_ = v___x_379_;
goto v___jp_354_;
}
v___jp_354_:
{
lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_356_ = lean_array_push(v_zs1_334_, v_h_342_);
v___x_357_ = l_Lean_Meta_mkLambdaFVars(v___x_356_, v___y_355_, v___x_329_, v___x_330_, v___x_329_, v___x_330_, v___x_331_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
lean_dec_ref(v___x_356_);
return v___x_357_;
}
}
else
{
lean_dec(v_a_351_);
lean_dec_ref(v_h_342_);
lean_dec(v___x_341_);
lean_dec_ref(v_params_340_);
lean_dec(v___x_339_);
lean_dec(v_v_338_);
lean_dec(v_indName_337_);
lean_dec_ref(v_zs1_334_);
return v___x_352_;
}
}
else
{
lean_dec_ref(v_h_342_);
lean_dec(v___x_341_);
lean_dec_ref(v_params_340_);
lean_dec(v___x_339_);
lean_dec(v_v_338_);
lean_dec(v_indName_337_);
lean_dec_ref(v_zs1_334_);
lean_dec_ref(v___f_333_);
lean_dec_ref(v_a_332_);
return v___x_350_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_380_ = _args[0];
lean_object* v_ism2_381_ = _args[1];
lean_object* v_motive_382_ = _args[2];
lean_object* v___x_383_ = _args[3];
lean_object* v___x_384_ = _args[4];
lean_object* v___x_385_ = _args[5];
lean_object* v_a_386_ = _args[6];
lean_object* v___f_387_ = _args[7];
lean_object* v_zs1_388_ = _args[8];
lean_object* v_val_389_ = _args[9];
lean_object* v___x_390_ = _args[10];
lean_object* v_indName_391_ = _args[11];
lean_object* v_v_392_ = _args[12];
lean_object* v___x_393_ = _args[13];
lean_object* v_params_394_ = _args[14];
lean_object* v___x_395_ = _args[15];
lean_object* v_h_396_ = _args[16];
lean_object* v___y_397_ = _args[17];
lean_object* v___y_398_ = _args[18];
lean_object* v___y_399_ = _args[19];
lean_object* v___y_400_ = _args[20];
lean_object* v___y_401_ = _args[21];
_start:
{
uint8_t v___x_20272__boxed_402_; uint8_t v___x_20273__boxed_403_; uint8_t v___x_20274__boxed_404_; lean_object* v_res_405_; 
v___x_20272__boxed_402_ = lean_unbox(v___x_383_);
v___x_20273__boxed_403_ = lean_unbox(v___x_384_);
v___x_20274__boxed_404_ = lean_unbox(v___x_385_);
v_res_405_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1(v___x_380_, v_ism2_381_, v_motive_382_, v___x_20272__boxed_402_, v___x_20273__boxed_403_, v___x_20274__boxed_404_, v_a_386_, v___f_387_, v_zs1_388_, v_val_389_, v___x_390_, v_indName_391_, v_v_392_, v___x_393_, v_params_394_, v___x_395_, v_h_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_);
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec(v___x_390_);
lean_dec_ref(v_val_389_);
lean_dec_ref(v_ism2_381_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0(lean_object* v___x_406_, lean_object* v_alts_407_, lean_object* v___x_408_, lean_object* v_zs1_409_, uint8_t v___x_410_, uint8_t v___x_411_, uint8_t v___x_412_, lean_object* v_zs2_413_, lean_object* v_x_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_420_ = lean_array_get_borrowed(v___x_406_, v_alts_407_, v___x_408_);
v___x_421_ = l_Array_append___redArg(v_zs1_409_, v_zs2_413_);
lean_inc(v___x_420_);
v___x_422_ = l_Lean_mkAppN(v___x_420_, v___x_421_);
lean_dec_ref(v___x_421_);
v___x_423_ = l_Lean_Meta_mkLambdaFVars(v_zs2_413_, v___x_422_, v___x_410_, v___x_411_, v___x_410_, v___x_411_, v___x_412_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0___boxed(lean_object* v___x_424_, lean_object* v_alts_425_, lean_object* v___x_426_, lean_object* v_zs1_427_, lean_object* v___x_428_, lean_object* v___x_429_, lean_object* v___x_430_, lean_object* v_zs2_431_, lean_object* v_x_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_){
_start:
{
uint8_t v___x_20384__boxed_438_; uint8_t v___x_20385__boxed_439_; uint8_t v___x_20386__boxed_440_; lean_object* v_res_441_; 
v___x_20384__boxed_438_ = lean_unbox(v___x_428_);
v___x_20385__boxed_439_ = lean_unbox(v___x_429_);
v___x_20386__boxed_440_ = lean_unbox(v___x_430_);
v_res_441_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0(v___x_424_, v_alts_425_, v___x_426_, v_zs1_427_, v___x_20384__boxed_438_, v___x_20385__boxed_439_, v___x_20386__boxed_440_, v_zs2_431_, v_x_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
lean_dec(v___y_436_);
lean_dec_ref(v___y_435_);
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec_ref(v_x_432_);
lean_dec_ref(v_zs2_431_);
lean_dec(v___x_426_);
lean_dec_ref(v_alts_425_);
lean_dec_ref(v___x_424_);
return v_res_441_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4(void){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v___x_448_ = lean_box(0);
v___x_449_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3));
v___x_450_ = l_Lean_mkConst(v___x_449_, v___x_448_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2(lean_object* v___x_453_, lean_object* v_alts_454_, lean_object* v___x_455_, uint8_t v___x_456_, uint8_t v___x_457_, uint8_t v___x_458_, lean_object* v___x_459_, lean_object* v___x_460_, lean_object* v_ism2_461_, lean_object* v_motive_462_, lean_object* v_a_463_, lean_object* v_val_464_, lean_object* v___x_465_, lean_object* v_indName_466_, lean_object* v_v_467_, lean_object* v___x_468_, lean_object* v_params_469_, lean_object* v___x_470_, lean_object* v___x_471_, lean_object* v___x_472_, lean_object* v_zs1_473_, lean_object* v_ctorRet1_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___f_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_480_ = lean_box(v___x_456_);
v___x_481_ = lean_box(v___x_457_);
v___x_482_ = lean_box(v___x_458_);
lean_inc_ref(v_zs1_473_);
lean_inc(v___x_455_);
v___f_483_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0___boxed), 14, 7);
lean_closure_set(v___f_483_, 0, v___x_453_);
lean_closure_set(v___f_483_, 1, v_alts_454_);
lean_closure_set(v___f_483_, 2, v___x_455_);
lean_closure_set(v___f_483_, 3, v_zs1_473_);
lean_closure_set(v___f_483_, 4, v___x_480_);
lean_closure_set(v___f_483_, 5, v___x_481_);
lean_closure_set(v___f_483_, 6, v___x_482_);
v___x_484_ = l_Lean_mkAppN(v___x_459_, v_zs1_473_);
v___x_485_ = lean_whnf(v_ctorRet1_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
if (lean_ptr_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v___y_488_; uint8_t v___x_506_; 
v_a_486_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_a_486_);
lean_dec_ref_known(v___x_485_, 1);
v___x_506_ = l_Lean_Expr_isApp(v_a_486_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; 
lean_dec(v_a_486_);
v___x_507_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
v___y_488_ = v___x_507_;
goto v___jp_487_;
}
else
{
lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_508_ = l_Lean_Expr_getAppNumArgs(v_a_486_);
v___x_509_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_508_, v_a_486_);
lean_dec(v_a_486_);
lean_dec(v___x_508_);
v___y_488_ = v___x_509_;
goto v___jp_487_;
}
v___jp_487_:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___f_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_489_ = lean_array_get_size(v___y_488_);
v___x_490_ = l_Array_toSubarray___redArg(v___y_488_, v___x_460_, v___x_489_);
v___x_491_ = l_Subarray_copy___redArg(v___x_490_);
v___x_492_ = lean_array_push(v___x_491_, v___x_484_);
v___x_493_ = lean_box(v___x_456_);
v___x_494_ = lean_box(v___x_457_);
v___x_495_ = lean_box(v___x_458_);
lean_inc(v___x_465_);
v___f_496_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1___boxed), 22, 16);
lean_closure_set(v___f_496_, 0, v___x_492_);
lean_closure_set(v___f_496_, 1, v_ism2_461_);
lean_closure_set(v___f_496_, 2, v_motive_462_);
lean_closure_set(v___f_496_, 3, v___x_493_);
lean_closure_set(v___f_496_, 4, v___x_494_);
lean_closure_set(v___f_496_, 5, v___x_495_);
lean_closure_set(v___f_496_, 6, v_a_463_);
lean_closure_set(v___f_496_, 7, v___f_483_);
lean_closure_set(v___f_496_, 8, v_zs1_473_);
lean_closure_set(v___f_496_, 9, v_val_464_);
lean_closure_set(v___f_496_, 10, v___x_465_);
lean_closure_set(v___f_496_, 11, v_indName_466_);
lean_closure_set(v___f_496_, 12, v_v_467_);
lean_closure_set(v___f_496_, 13, v___x_468_);
lean_closure_set(v___f_496_, 14, v_params_469_);
lean_closure_set(v___f_496_, 15, v___x_470_);
v___x_497_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1));
v___x_498_ = l_Lean_Level_ofNat(v___x_465_);
lean_dec(v___x_465_);
v___x_499_ = lean_box(0);
v___x_500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_500_, 0, v___x_498_);
lean_ctor_set(v___x_500_, 1, v___x_499_);
v___x_501_ = l_Lean_mkConst(v___x_497_, v___x_500_);
v___x_502_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4);
v___x_503_ = l_Lean_mkRawNatLit(v___x_455_);
v___x_504_ = l_Lean_mkApp3(v___x_501_, v___x_502_, v___x_471_, v___x_503_);
v___x_505_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_472_, v___x_504_, v___f_496_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
return v___x_505_;
}
}
else
{
lean_dec_ref(v___x_484_);
lean_dec_ref(v___f_483_);
lean_dec_ref(v_zs1_473_);
lean_dec(v___x_472_);
lean_dec_ref(v___x_471_);
lean_dec(v___x_470_);
lean_dec_ref(v_params_469_);
lean_dec(v___x_468_);
lean_dec(v_v_467_);
lean_dec(v_indName_466_);
lean_dec(v___x_465_);
lean_dec_ref(v_val_464_);
lean_dec_ref(v_a_463_);
lean_dec_ref(v_motive_462_);
lean_dec_ref(v_ism2_461_);
lean_dec(v___x_460_);
lean_dec(v___x_455_);
return v___x_485_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_510_ = _args[0];
lean_object* v_alts_511_ = _args[1];
lean_object* v___x_512_ = _args[2];
lean_object* v___x_513_ = _args[3];
lean_object* v___x_514_ = _args[4];
lean_object* v___x_515_ = _args[5];
lean_object* v___x_516_ = _args[6];
lean_object* v___x_517_ = _args[7];
lean_object* v_ism2_518_ = _args[8];
lean_object* v_motive_519_ = _args[9];
lean_object* v_a_520_ = _args[10];
lean_object* v_val_521_ = _args[11];
lean_object* v___x_522_ = _args[12];
lean_object* v_indName_523_ = _args[13];
lean_object* v_v_524_ = _args[14];
lean_object* v___x_525_ = _args[15];
lean_object* v_params_526_ = _args[16];
lean_object* v___x_527_ = _args[17];
lean_object* v___x_528_ = _args[18];
lean_object* v___x_529_ = _args[19];
lean_object* v_zs1_530_ = _args[20];
lean_object* v_ctorRet1_531_ = _args[21];
lean_object* v___y_532_ = _args[22];
lean_object* v___y_533_ = _args[23];
lean_object* v___y_534_ = _args[24];
lean_object* v___y_535_ = _args[25];
lean_object* v___y_536_ = _args[26];
_start:
{
uint8_t v___x_20447__boxed_537_; uint8_t v___x_20448__boxed_538_; uint8_t v___x_20449__boxed_539_; lean_object* v_res_540_; 
v___x_20447__boxed_537_ = lean_unbox(v___x_513_);
v___x_20448__boxed_538_ = lean_unbox(v___x_514_);
v___x_20449__boxed_539_ = lean_unbox(v___x_515_);
v_res_540_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2(v___x_510_, v_alts_511_, v___x_512_, v___x_20447__boxed_537_, v___x_20448__boxed_538_, v___x_20449__boxed_539_, v___x_516_, v___x_517_, v_ism2_518_, v_motive_519_, v_a_520_, v_val_521_, v___x_522_, v_indName_523_, v_v_524_, v___x_525_, v_params_526_, v___x_527_, v___x_528_, v___x_529_, v_zs1_530_, v_ctorRet1_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_);
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(lean_object* v_tail_544_, lean_object* v_params_545_, lean_object* v_alts_546_, lean_object* v___x_547_, lean_object* v_ism2_548_, lean_object* v_motive_549_, lean_object* v_val_550_, lean_object* v_indName_551_, lean_object* v___x_552_, lean_object* v___x_553_, lean_object* v___x_554_, size_t v_sz_555_, size_t v_i_556_, lean_object* v_bs_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
uint8_t v___x_563_; 
v___x_563_ = lean_usize_dec_lt(v_i_556_, v_sz_555_);
if (v___x_563_ == 0)
{
lean_object* v___x_564_; 
lean_dec_ref(v___x_554_);
lean_dec(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_indName_551_);
lean_dec_ref(v_val_550_);
lean_dec_ref(v_motive_549_);
lean_dec_ref(v_ism2_548_);
lean_dec(v___x_547_);
lean_dec_ref(v_alts_546_);
lean_dec_ref(v_params_545_);
lean_dec(v_tail_544_);
v___x_564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_564_, 0, v_bs_557_);
return v___x_564_;
}
else
{
lean_object* v___x_565_; uint8_t v___x_566_; uint8_t v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v_v_570_; lean_object* v___x_571_; lean_object* v_bs_x27_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_565_ = l_Lean_instInhabitedExpr;
v___x_566_ = 0;
v___x_567_ = 1;
v___x_568_ = lean_unsigned_to_nat(1u);
v___x_569_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
v_v_570_ = lean_array_uget(v_bs_557_, v_i_556_);
v___x_571_ = lean_unsigned_to_nat(0u);
v_bs_x27_572_ = lean_array_uset(v_bs_557_, v_i_556_, v___x_571_);
v___x_573_ = lean_usize_to_nat(v_i_556_);
lean_inc(v_tail_544_);
lean_inc(v_v_570_);
v___x_574_ = l_Lean_mkConst(v_v_570_, v_tail_544_);
v___x_575_ = l_Lean_mkAppN(v___x_574_, v_params_545_);
lean_inc_ref(v___x_575_);
v___x_576_ = lean_infer_type(v___x_575_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
if (lean_ptr_tag(v___x_576_) == 0)
{
lean_object* v_a_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___f_581_; lean_object* v___x_582_; 
v_a_577_ = lean_ctor_get(v___x_576_, 0);
lean_inc_n(v_a_577_, 2);
lean_dec_ref_known(v___x_576_, 1);
v___x_578_ = lean_box(v___x_566_);
v___x_579_ = lean_box(v___x_563_);
v___x_580_ = lean_box(v___x_567_);
lean_inc_ref(v___x_554_);
lean_inc(v___x_553_);
lean_inc_ref(v_params_545_);
lean_inc(v___x_552_);
lean_inc(v_indName_551_);
lean_inc_ref(v_val_550_);
lean_inc_ref(v_motive_549_);
lean_inc_ref(v_ism2_548_);
lean_inc(v___x_547_);
lean_inc_ref(v_alts_546_);
v___f_581_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___boxed), 27, 20);
lean_closure_set(v___f_581_, 0, v___x_565_);
lean_closure_set(v___f_581_, 1, v_alts_546_);
lean_closure_set(v___f_581_, 2, v___x_573_);
lean_closure_set(v___f_581_, 3, v___x_578_);
lean_closure_set(v___f_581_, 4, v___x_579_);
lean_closure_set(v___f_581_, 5, v___x_580_);
lean_closure_set(v___f_581_, 6, v___x_575_);
lean_closure_set(v___f_581_, 7, v___x_547_);
lean_closure_set(v___f_581_, 8, v_ism2_548_);
lean_closure_set(v___f_581_, 9, v_motive_549_);
lean_closure_set(v___f_581_, 10, v_a_577_);
lean_closure_set(v___f_581_, 11, v_val_550_);
lean_closure_set(v___f_581_, 12, v___x_568_);
lean_closure_set(v___f_581_, 13, v_indName_551_);
lean_closure_set(v___f_581_, 14, v_v_570_);
lean_closure_set(v___f_581_, 15, v___x_552_);
lean_closure_set(v___f_581_, 16, v_params_545_);
lean_closure_set(v___f_581_, 17, v___x_553_);
lean_closure_set(v___f_581_, 18, v___x_554_);
lean_closure_set(v___f_581_, 19, v___x_569_);
v___x_582_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_577_, v___f_581_, v___x_566_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
if (lean_ptr_tag(v___x_582_) == 0)
{
lean_object* v_a_583_; size_t v___x_584_; size_t v___x_585_; lean_object* v___x_586_; 
v_a_583_ = lean_ctor_get(v___x_582_, 0);
lean_inc(v_a_583_);
lean_dec_ref_known(v___x_582_, 1);
v___x_584_ = ((size_t)1ULL);
v___x_585_ = lean_usize_add(v_i_556_, v___x_584_);
v___x_586_ = lean_array_uset(v_bs_x27_572_, v_i_556_, v_a_583_);
v_i_556_ = v___x_585_;
v_bs_557_ = v___x_586_;
goto _start;
}
else
{
lean_object* v_a_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_595_; 
lean_dec_ref(v_bs_x27_572_);
lean_dec_ref(v___x_554_);
lean_dec(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_indName_551_);
lean_dec_ref(v_val_550_);
lean_dec_ref(v_motive_549_);
lean_dec_ref(v_ism2_548_);
lean_dec(v___x_547_);
lean_dec_ref(v_alts_546_);
lean_dec_ref(v_params_545_);
lean_dec(v_tail_544_);
v_a_588_ = lean_ctor_get(v___x_582_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v___x_582_);
if (v_isSharedCheck_595_ == 0)
{
v___x_590_ = v___x_582_;
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_a_588_);
lean_dec(v___x_582_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_593_; 
if (v_isShared_591_ == 0)
{
v___x_593_ = v___x_590_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_a_588_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
else
{
lean_object* v_a_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_603_; 
lean_dec_ref(v___x_575_);
lean_dec(v___x_573_);
lean_dec_ref(v_bs_x27_572_);
lean_dec(v_v_570_);
lean_dec_ref(v___x_554_);
lean_dec(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_indName_551_);
lean_dec_ref(v_val_550_);
lean_dec_ref(v_motive_549_);
lean_dec_ref(v_ism2_548_);
lean_dec(v___x_547_);
lean_dec_ref(v_alts_546_);
lean_dec_ref(v_params_545_);
lean_dec(v_tail_544_);
v_a_596_ = lean_ctor_get(v___x_576_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v___x_576_);
if (v_isSharedCheck_603_ == 0)
{
v___x_598_ = v___x_576_;
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_a_596_);
lean_dec(v___x_576_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_601_; 
if (v_isShared_599_ == 0)
{
v___x_601_ = v___x_598_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_a_596_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___boxed(lean_object** _args){
lean_object* v_tail_604_ = _args[0];
lean_object* v_params_605_ = _args[1];
lean_object* v_alts_606_ = _args[2];
lean_object* v___x_607_ = _args[3];
lean_object* v_ism2_608_ = _args[4];
lean_object* v_motive_609_ = _args[5];
lean_object* v_val_610_ = _args[6];
lean_object* v_indName_611_ = _args[7];
lean_object* v___x_612_ = _args[8];
lean_object* v___x_613_ = _args[9];
lean_object* v___x_614_ = _args[10];
lean_object* v_sz_615_ = _args[11];
lean_object* v_i_616_ = _args[12];
lean_object* v_bs_617_ = _args[13];
lean_object* v___y_618_ = _args[14];
lean_object* v___y_619_ = _args[15];
lean_object* v___y_620_ = _args[16];
lean_object* v___y_621_ = _args[17];
lean_object* v___y_622_ = _args[18];
_start:
{
size_t v_sz_boxed_623_; size_t v_i_boxed_624_; lean_object* v_res_625_; 
v_sz_boxed_623_ = lean_unbox_usize(v_sz_615_);
lean_dec(v_sz_615_);
v_i_boxed_624_ = lean_unbox_usize(v_i_616_);
lean_dec(v_i_616_);
v_res_625_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_604_, v_params_605_, v_alts_606_, v___x_607_, v_ism2_608_, v_motive_609_, v_val_610_, v_indName_611_, v___x_612_, v___x_613_, v___x_614_, v_sz_boxed_623_, v_i_boxed_624_, v_bs_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0(lean_object* v_motive_626_, lean_object* v___x_627_, lean_object* v_a_628_, lean_object* v_ism1_629_, uint8_t v___x_630_, uint8_t v___x_631_, uint8_t v___x_632_, lean_object* v_name_633_, lean_object* v___x_634_, lean_object* v_params_635_, lean_object* v___x_636_, lean_object* v_tail_637_, lean_object* v_alts_638_, lean_object* v_numParams_639_, lean_object* v_ism2_640_, lean_object* v_val_641_, lean_object* v_indName_642_, lean_object* v___x_643_, lean_object* v___x_644_, lean_object* v___x_645_, lean_object* v_heq_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v___x_652_; lean_object* v___x_653_; 
lean_inc_ref(v_motive_626_);
v___x_652_ = l_Lean_mkAppN(v_motive_626_, v___x_627_);
v___x_653_ = l_Lean_mkArrow(v_a_628_, v___x_652_, v___y_649_, v___y_650_);
if (lean_ptr_tag(v___x_653_) == 0)
{
lean_object* v_a_654_; lean_object* v___x_655_; 
v_a_654_ = lean_ctor_get(v___x_653_, 0);
lean_inc(v_a_654_);
lean_dec_ref_known(v___x_653_, 1);
v___x_655_ = l_Lean_Meta_mkLambdaFVars(v_ism1_629_, v_a_654_, v___x_630_, v___x_631_, v___x_630_, v___x_631_, v___x_632_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
if (lean_ptr_tag(v___x_655_) == 0)
{
lean_object* v_a_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; size_t v_sz_661_; size_t v___x_662_; lean_object* v___x_663_; 
v_a_656_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_a_656_);
lean_dec_ref_known(v___x_655_, 1);
lean_inc(v___x_634_);
v___x_657_ = l_Lean_mkConst(v_name_633_, v___x_634_);
v___x_658_ = l_Lean_mkAppN(v___x_657_, v_params_635_);
v___x_659_ = l_Lean_Expr_app___override(v___x_658_, v_a_656_);
v___x_660_ = l_Lean_mkAppN(v___x_659_, v_ism1_629_);
v_sz_661_ = lean_array_size(v___x_636_);
v___x_662_ = ((size_t)0ULL);
lean_inc_ref(v_motive_626_);
lean_inc_ref(v_ism2_640_);
lean_inc_ref(v_alts_638_);
lean_inc_ref(v_params_635_);
v___x_663_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_637_, v_params_635_, v_alts_638_, v_numParams_639_, v_ism2_640_, v_motive_626_, v_val_641_, v_indName_642_, v___x_634_, v___x_643_, v___x_644_, v_sz_661_, v___x_662_, v___x_636_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
if (lean_ptr_tag(v___x_663_) == 0)
{
lean_object* v_a_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v_a_664_ = lean_ctor_get(v___x_663_, 0);
lean_inc(v_a_664_);
lean_dec_ref_known(v___x_663_, 1);
v___x_665_ = l_Lean_mkAppN(v___x_660_, v_a_664_);
lean_dec(v_a_664_);
lean_inc_ref(v_heq_646_);
v___x_666_ = l_Lean_Meta_mkEqSymm(v_heq_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
if (lean_ptr_tag(v___x_666_) == 0)
{
lean_object* v_a_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
v_a_667_ = lean_ctor_get(v___x_666_, 0);
lean_inc(v_a_667_);
lean_dec_ref_known(v___x_666_, 1);
v___x_668_ = l_Lean_Expr_app___override(v___x_665_, v_a_667_);
v___x_669_ = lean_mk_empty_array_with_capacity(v___x_645_);
lean_inc_ref(v___x_669_);
v___x_670_ = lean_array_push(v___x_669_, v_motive_626_);
v___x_671_ = l_Array_append___redArg(v_params_635_, v___x_670_);
lean_dec_ref(v___x_670_);
v___x_672_ = l_Array_append___redArg(v___x_671_, v_ism1_629_);
v___x_673_ = l_Array_append___redArg(v___x_672_, v_ism2_640_);
lean_dec_ref(v_ism2_640_);
v___x_674_ = lean_array_push(v___x_669_, v_heq_646_);
v___x_675_ = l_Array_append___redArg(v___x_673_, v___x_674_);
lean_dec_ref(v___x_674_);
v___x_676_ = l_Array_append___redArg(v___x_675_, v_alts_638_);
lean_dec_ref(v_alts_638_);
v___x_677_ = l_Lean_Meta_mkLambdaFVars(v___x_676_, v___x_668_, v___x_630_, v___x_631_, v___x_630_, v___x_631_, v___x_632_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
lean_dec_ref(v___x_676_);
return v___x_677_;
}
else
{
lean_dec_ref(v___x_665_);
lean_dec_ref(v_heq_646_);
lean_dec_ref(v_ism2_640_);
lean_dec_ref(v_alts_638_);
lean_dec_ref(v_params_635_);
lean_dec_ref(v_motive_626_);
return v___x_666_;
}
}
else
{
lean_object* v_a_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_685_; 
lean_dec_ref(v___x_660_);
lean_dec_ref(v_heq_646_);
lean_dec_ref(v_ism2_640_);
lean_dec_ref(v_alts_638_);
lean_dec_ref(v_params_635_);
lean_dec_ref(v_motive_626_);
v_a_678_ = lean_ctor_get(v___x_663_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_663_);
if (v_isSharedCheck_685_ == 0)
{
v___x_680_ = v___x_663_;
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_a_678_);
lean_dec(v___x_663_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_685_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_683_; 
if (v_isShared_681_ == 0)
{
v___x_683_ = v___x_680_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v_a_678_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
}
else
{
lean_dec_ref(v_heq_646_);
lean_dec_ref(v___x_644_);
lean_dec(v___x_643_);
lean_dec(v_indName_642_);
lean_dec_ref(v_val_641_);
lean_dec_ref(v_ism2_640_);
lean_dec(v_numParams_639_);
lean_dec_ref(v_alts_638_);
lean_dec(v_tail_637_);
lean_dec_ref(v___x_636_);
lean_dec_ref(v_params_635_);
lean_dec(v___x_634_);
lean_dec(v_name_633_);
lean_dec_ref(v_motive_626_);
return v___x_655_;
}
}
else
{
lean_dec_ref(v_heq_646_);
lean_dec_ref(v___x_644_);
lean_dec(v___x_643_);
lean_dec(v_indName_642_);
lean_dec_ref(v_val_641_);
lean_dec_ref(v_ism2_640_);
lean_dec(v_numParams_639_);
lean_dec_ref(v_alts_638_);
lean_dec(v_tail_637_);
lean_dec_ref(v___x_636_);
lean_dec_ref(v_params_635_);
lean_dec(v___x_634_);
lean_dec(v_name_633_);
lean_dec_ref(v_motive_626_);
return v___x_653_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0___boxed(lean_object** _args){
lean_object* v_motive_686_ = _args[0];
lean_object* v___x_687_ = _args[1];
lean_object* v_a_688_ = _args[2];
lean_object* v_ism1_689_ = _args[3];
lean_object* v___x_690_ = _args[4];
lean_object* v___x_691_ = _args[5];
lean_object* v___x_692_ = _args[6];
lean_object* v_name_693_ = _args[7];
lean_object* v___x_694_ = _args[8];
lean_object* v_params_695_ = _args[9];
lean_object* v___x_696_ = _args[10];
lean_object* v_tail_697_ = _args[11];
lean_object* v_alts_698_ = _args[12];
lean_object* v_numParams_699_ = _args[13];
lean_object* v_ism2_700_ = _args[14];
lean_object* v_val_701_ = _args[15];
lean_object* v_indName_702_ = _args[16];
lean_object* v___x_703_ = _args[17];
lean_object* v___x_704_ = _args[18];
lean_object* v___x_705_ = _args[19];
lean_object* v_heq_706_ = _args[20];
lean_object* v___y_707_ = _args[21];
lean_object* v___y_708_ = _args[22];
lean_object* v___y_709_ = _args[23];
lean_object* v___y_710_ = _args[24];
lean_object* v___y_711_ = _args[25];
_start:
{
uint8_t v___x_20696__boxed_712_; uint8_t v___x_20697__boxed_713_; uint8_t v___x_20698__boxed_714_; lean_object* v_res_715_; 
v___x_20696__boxed_712_ = lean_unbox(v___x_690_);
v___x_20697__boxed_713_ = lean_unbox(v___x_691_);
v___x_20698__boxed_714_ = lean_unbox(v___x_692_);
v_res_715_ = l_Lean_mkCasesOnSameCtorHet___lam__0(v_motive_686_, v___x_687_, v_a_688_, v_ism1_689_, v___x_20696__boxed_712_, v___x_20697__boxed_713_, v___x_20698__boxed_714_, v_name_693_, v___x_694_, v_params_695_, v___x_696_, v_tail_697_, v_alts_698_, v_numParams_699_, v_ism2_700_, v_val_701_, v_indName_702_, v___x_703_, v___x_704_, v___x_705_, v_heq_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
lean_dec(v___x_705_);
lean_dec_ref(v_ism1_689_);
lean_dec_ref(v___x_687_);
return v_res_715_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1(lean_object* v_indName_716_, lean_object* v_tail_717_, lean_object* v_params_718_, lean_object* v_ism1_719_, lean_object* v_ism2_720_, lean_object* v_motive_721_, lean_object* v___x_722_, uint8_t v___x_723_, uint8_t v___x_724_, uint8_t v___x_725_, lean_object* v_name_726_, lean_object* v___x_727_, lean_object* v___x_728_, lean_object* v_numParams_729_, lean_object* v_val_730_, lean_object* v___x_731_, lean_object* v___x_732_, lean_object* v_alts_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
lean_inc(v_indName_716_);
v___x_739_ = l_Lean_mkCtorIdxName(v_indName_716_);
lean_inc(v_tail_717_);
v___x_740_ = l_Lean_mkConst(v___x_739_, v_tail_717_);
lean_inc_ref_n(v_params_718_, 2);
v___x_741_ = l_Array_append___redArg(v_params_718_, v_ism1_719_);
lean_inc_ref(v___x_740_);
v___x_742_ = l_Lean_mkAppN(v___x_740_, v___x_741_);
lean_dec_ref(v___x_741_);
v___x_743_ = l_Array_append___redArg(v_params_718_, v_ism2_720_);
v___x_744_ = l_Lean_mkAppN(v___x_740_, v___x_743_);
lean_dec_ref(v___x_743_);
lean_inc_ref(v___x_744_);
lean_inc_ref(v___x_742_);
v___x_745_ = l_Lean_Meta_mkEq(v___x_742_, v___x_744_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
if (lean_ptr_tag(v___x_745_) == 0)
{
lean_object* v_a_746_; lean_object* v___x_747_; 
v_a_746_ = lean_ctor_get(v___x_745_, 0);
lean_inc(v_a_746_);
lean_dec_ref_known(v___x_745_, 1);
lean_inc_ref(v___x_744_);
v___x_747_ = l_Lean_Meta_mkEq(v___x_744_, v___x_742_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
if (lean_ptr_tag(v___x_747_) == 0)
{
lean_object* v_a_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___f_752_; lean_object* v___x_753_; lean_object* v___x_754_; 
v_a_748_ = lean_ctor_get(v___x_747_, 0);
lean_inc(v_a_748_);
lean_dec_ref_known(v___x_747_, 1);
v___x_749_ = lean_box(v___x_723_);
v___x_750_ = lean_box(v___x_724_);
v___x_751_ = lean_box(v___x_725_);
v___f_752_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__0___boxed), 26, 20);
lean_closure_set(v___f_752_, 0, v_motive_721_);
lean_closure_set(v___f_752_, 1, v___x_722_);
lean_closure_set(v___f_752_, 2, v_a_748_);
lean_closure_set(v___f_752_, 3, v_ism1_719_);
lean_closure_set(v___f_752_, 4, v___x_749_);
lean_closure_set(v___f_752_, 5, v___x_750_);
lean_closure_set(v___f_752_, 6, v___x_751_);
lean_closure_set(v___f_752_, 7, v_name_726_);
lean_closure_set(v___f_752_, 8, v___x_727_);
lean_closure_set(v___f_752_, 9, v_params_718_);
lean_closure_set(v___f_752_, 10, v___x_728_);
lean_closure_set(v___f_752_, 11, v_tail_717_);
lean_closure_set(v___f_752_, 12, v_alts_733_);
lean_closure_set(v___f_752_, 13, v_numParams_729_);
lean_closure_set(v___f_752_, 14, v_ism2_720_);
lean_closure_set(v___f_752_, 15, v_val_730_);
lean_closure_set(v___f_752_, 16, v_indName_716_);
lean_closure_set(v___f_752_, 17, v___x_731_);
lean_closure_set(v___f_752_, 18, v___x_744_);
lean_closure_set(v___f_752_, 19, v___x_732_);
v___x_753_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
v___x_754_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_753_, v_a_746_, v___f_752_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
return v___x_754_;
}
else
{
lean_dec(v_a_746_);
lean_dec_ref(v___x_744_);
lean_dec_ref(v_alts_733_);
lean_dec(v___x_732_);
lean_dec(v___x_731_);
lean_dec_ref(v_val_730_);
lean_dec(v_numParams_729_);
lean_dec_ref(v___x_728_);
lean_dec(v___x_727_);
lean_dec(v_name_726_);
lean_dec_ref(v___x_722_);
lean_dec_ref(v_motive_721_);
lean_dec_ref(v_ism2_720_);
lean_dec_ref(v_ism1_719_);
lean_dec_ref(v_params_718_);
lean_dec(v_tail_717_);
lean_dec(v_indName_716_);
return v___x_747_;
}
}
else
{
lean_dec_ref(v___x_744_);
lean_dec_ref(v___x_742_);
lean_dec_ref(v_alts_733_);
lean_dec(v___x_732_);
lean_dec(v___x_731_);
lean_dec_ref(v_val_730_);
lean_dec(v_numParams_729_);
lean_dec_ref(v___x_728_);
lean_dec(v___x_727_);
lean_dec(v_name_726_);
lean_dec_ref(v___x_722_);
lean_dec_ref(v_motive_721_);
lean_dec_ref(v_ism2_720_);
lean_dec_ref(v_ism1_719_);
lean_dec_ref(v_params_718_);
lean_dec(v_tail_717_);
lean_dec(v_indName_716_);
return v___x_745_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1___boxed(lean_object** _args){
lean_object* v_indName_755_ = _args[0];
lean_object* v_tail_756_ = _args[1];
lean_object* v_params_757_ = _args[2];
lean_object* v_ism1_758_ = _args[3];
lean_object* v_ism2_759_ = _args[4];
lean_object* v_motive_760_ = _args[5];
lean_object* v___x_761_ = _args[6];
lean_object* v___x_762_ = _args[7];
lean_object* v___x_763_ = _args[8];
lean_object* v___x_764_ = _args[9];
lean_object* v_name_765_ = _args[10];
lean_object* v___x_766_ = _args[11];
lean_object* v___x_767_ = _args[12];
lean_object* v_numParams_768_ = _args[13];
lean_object* v_val_769_ = _args[14];
lean_object* v___x_770_ = _args[15];
lean_object* v___x_771_ = _args[16];
lean_object* v_alts_772_ = _args[17];
lean_object* v___y_773_ = _args[18];
lean_object* v___y_774_ = _args[19];
lean_object* v___y_775_ = _args[20];
lean_object* v___y_776_ = _args[21];
lean_object* v___y_777_ = _args[22];
_start:
{
uint8_t v___x_20819__boxed_778_; uint8_t v___x_20820__boxed_779_; uint8_t v___x_20821__boxed_780_; lean_object* v_res_781_; 
v___x_20819__boxed_778_ = lean_unbox(v___x_762_);
v___x_20820__boxed_779_ = lean_unbox(v___x_763_);
v___x_20821__boxed_780_ = lean_unbox(v___x_764_);
v_res_781_ = l_Lean_mkCasesOnSameCtorHet___lam__1(v_indName_755_, v_tail_756_, v_params_757_, v_ism1_758_, v_ism2_759_, v_motive_760_, v___x_761_, v___x_20819__boxed_778_, v___x_20820__boxed_779_, v___x_20821__boxed_780_, v_name_765_, v___x_766_, v___x_767_, v_numParams_768_, v_val_769_, v___x_770_, v___x_771_, v_alts_772_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
lean_dec(v___y_776_);
lean_dec_ref(v___y_775_);
lean_dec(v___y_774_);
lean_dec_ref(v___y_773_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0(lean_object* v_snd_782_, lean_object* v_x_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_){
_start:
{
lean_object* v___x_789_; 
v___x_789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_789_, 0, v_snd_782_);
return v___x_789_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0___boxed(lean_object* v_snd_790_, lean_object* v_x_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0(v_snd_790_, v_x_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_);
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec_ref(v_x_791_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(size_t v_sz_798_, size_t v_i_799_, lean_object* v_bs_800_){
_start:
{
uint8_t v___x_801_; 
v___x_801_ = lean_usize_dec_lt(v_i_799_, v_sz_798_);
if (v___x_801_ == 0)
{
return v_bs_800_;
}
else
{
lean_object* v_v_802_; lean_object* v_fst_803_; lean_object* v_snd_804_; lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_818_; 
v_v_802_ = lean_array_uget(v_bs_800_, v_i_799_);
v_fst_803_ = lean_ctor_get(v_v_802_, 0);
v_snd_804_ = lean_ctor_get(v_v_802_, 1);
v_isSharedCheck_818_ = !lean_is_exclusive(v_v_802_);
if (v_isSharedCheck_818_ == 0)
{
v___x_806_ = v_v_802_;
v_isShared_807_ = v_isSharedCheck_818_;
goto v_resetjp_805_;
}
else
{
lean_inc(v_snd_804_);
lean_inc(v_fst_803_);
lean_dec(v_v_802_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_818_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
lean_object* v___x_808_; lean_object* v_bs_x27_809_; lean_object* v___f_810_; lean_object* v___x_812_; 
v___x_808_ = lean_unsigned_to_nat(0u);
v_bs_x27_809_ = lean_array_uset(v_bs_800_, v_i_799_, v___x_808_);
v___f_810_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0___boxed), 7, 1);
lean_closure_set(v___f_810_, 0, v_snd_804_);
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 1, v___f_810_);
v___x_812_ = v___x_806_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v_fst_803_);
lean_ctor_set(v_reuseFailAlloc_817_, 1, v___f_810_);
v___x_812_ = v_reuseFailAlloc_817_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
size_t v___x_813_; size_t v___x_814_; lean_object* v___x_815_; 
v___x_813_ = ((size_t)1ULL);
v___x_814_ = lean_usize_add(v_i_799_, v___x_813_);
v___x_815_ = lean_array_uset(v_bs_x27_809_, v_i_799_, v___x_812_);
v_i_799_ = v___x_814_;
v_bs_800_ = v___x_815_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___boxed(lean_object* v_sz_819_, lean_object* v_i_820_, lean_object* v_bs_821_){
_start:
{
size_t v_sz_boxed_822_; size_t v_i_boxed_823_; lean_object* v_res_824_; 
v_sz_boxed_822_ = lean_unbox_usize(v_sz_819_);
lean_dec(v_sz_819_);
v_i_boxed_823_ = lean_unbox_usize(v_i_820_);
lean_dec(v_i_820_);
v_res_824_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_boxed_822_, v_i_boxed_823_, v_bs_821_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0(lean_object* v___x_825_, lean_object* v___x_826_, lean_object* v_a_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_){
_start:
{
lean_object* v___x_19913__overap_833_; lean_object* v___x_834_; 
v___x_19913__overap_833_ = l_instInhabitedOfMonad___redArg(v___x_825_, v___x_826_);
lean_inc(v___y_831_);
lean_inc_ref(v___y_830_);
lean_inc(v___y_829_);
lean_inc_ref(v___y_828_);
v___x_834_ = lean_apply_5(v___x_19913__overap_833_, v___y_828_, v___y_829_, v___y_830_, v___y_831_, lean_box(0));
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed(lean_object* v___x_835_, lean_object* v___x_836_, lean_object* v_a_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_){
_start:
{
lean_object* v_res_843_; 
v_res_843_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0(v___x_835_, v___x_836_, v_a_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_);
lean_dec(v___y_841_);
lean_dec_ref(v___y_840_);
lean_dec(v___y_839_);
lean_dec_ref(v___y_838_);
lean_dec_ref(v_a_837_);
return v_res_843_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0(void){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = l_instMonadEIO___redArg();
return v___x_844_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1(void){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; 
v___x_845_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0);
v___x_846_ = l_StateRefT_x27_instMonad___redArg(v___x_845_);
return v___x_846_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1___boxed(lean_object* v_acc_851_, lean_object* v_declInfos_852_, lean_object* v_k_853_, lean_object* v_kind_854_, lean_object* v_x_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_){
_start:
{
uint8_t v_kind_boxed_861_; lean_object* v_res_862_; 
v_kind_boxed_861_ = lean_unbox(v_kind_854_);
v_res_862_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1(v_acc_851_, v_declInfos_852_, v_k_853_, v_kind_boxed_861_, v_x_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_);
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
return v_res_862_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(lean_object* v_declInfos_863_, lean_object* v_k_864_, uint8_t v_kind_865_, lean_object* v_acc_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
lean_object* v___x_872_; lean_object* v_toApplicative_873_; lean_object* v_toFunctor_874_; lean_object* v_toSeq_875_; lean_object* v_toSeqLeft_876_; lean_object* v_toSeqRight_877_; lean_object* v___f_878_; lean_object* v___f_879_; lean_object* v___f_880_; lean_object* v___f_881_; lean_object* v___x_882_; lean_object* v___f_883_; lean_object* v___f_884_; lean_object* v___f_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v_toApplicative_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_939_; 
v___x_872_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1);
v_toApplicative_873_ = lean_ctor_get(v___x_872_, 0);
v_toFunctor_874_ = lean_ctor_get(v_toApplicative_873_, 0);
v_toSeq_875_ = lean_ctor_get(v_toApplicative_873_, 2);
v_toSeqLeft_876_ = lean_ctor_get(v_toApplicative_873_, 3);
v_toSeqRight_877_ = lean_ctor_get(v_toApplicative_873_, 4);
v___f_878_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2));
v___f_879_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3));
lean_inc_ref_n(v_toFunctor_874_, 2);
v___f_880_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_880_, 0, v_toFunctor_874_);
v___f_881_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_881_, 0, v_toFunctor_874_);
v___x_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_882_, 0, v___f_880_);
lean_ctor_set(v___x_882_, 1, v___f_881_);
lean_inc(v_toSeqRight_877_);
v___f_883_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_883_, 0, v_toSeqRight_877_);
lean_inc(v_toSeqLeft_876_);
v___f_884_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_884_, 0, v_toSeqLeft_876_);
lean_inc(v_toSeq_875_);
v___f_885_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_885_, 0, v_toSeq_875_);
v___x_886_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_886_, 0, v___x_882_);
lean_ctor_set(v___x_886_, 1, v___f_878_);
lean_ctor_set(v___x_886_, 2, v___f_885_);
lean_ctor_set(v___x_886_, 3, v___f_884_);
lean_ctor_set(v___x_886_, 4, v___f_883_);
v___x_887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_886_);
lean_ctor_set(v___x_887_, 1, v___f_879_);
v___x_888_ = l_StateRefT_x27_instMonad___redArg(v___x_887_);
v_toApplicative_889_ = lean_ctor_get(v___x_888_, 0);
v_isSharedCheck_939_ = !lean_is_exclusive(v___x_888_);
if (v_isSharedCheck_939_ == 0)
{
lean_object* v_unused_940_; 
v_unused_940_ = lean_ctor_get(v___x_888_, 1);
lean_dec(v_unused_940_);
v___x_891_ = v___x_888_;
v_isShared_892_ = v_isSharedCheck_939_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_toApplicative_889_);
lean_dec(v___x_888_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_939_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v_toFunctor_893_; lean_object* v_toSeq_894_; lean_object* v_toSeqLeft_895_; lean_object* v_toSeqRight_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_937_; 
v_toFunctor_893_ = lean_ctor_get(v_toApplicative_889_, 0);
v_toSeq_894_ = lean_ctor_get(v_toApplicative_889_, 2);
v_toSeqLeft_895_ = lean_ctor_get(v_toApplicative_889_, 3);
v_toSeqRight_896_ = lean_ctor_get(v_toApplicative_889_, 4);
v_isSharedCheck_937_ = !lean_is_exclusive(v_toApplicative_889_);
if (v_isSharedCheck_937_ == 0)
{
lean_object* v_unused_938_; 
v_unused_938_ = lean_ctor_get(v_toApplicative_889_, 1);
lean_dec(v_unused_938_);
v___x_898_ = v_toApplicative_889_;
v_isShared_899_ = v_isSharedCheck_937_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_toSeqRight_896_);
lean_inc(v_toSeqLeft_895_);
lean_inc(v_toSeq_894_);
lean_inc(v_toFunctor_893_);
lean_dec(v_toApplicative_889_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_937_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
lean_object* v___f_900_; lean_object* v___f_901_; lean_object* v___f_902_; lean_object* v___f_903_; lean_object* v___x_904_; lean_object* v___f_905_; lean_object* v___f_906_; lean_object* v___f_907_; lean_object* v___x_909_; 
v___f_900_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4));
v___f_901_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5));
lean_inc_ref(v_toFunctor_893_);
v___f_902_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_902_, 0, v_toFunctor_893_);
v___f_903_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_903_, 0, v_toFunctor_893_);
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v___f_902_);
lean_ctor_set(v___x_904_, 1, v___f_903_);
v___f_905_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_905_, 0, v_toSeqRight_896_);
v___f_906_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_906_, 0, v_toSeqLeft_895_);
v___f_907_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_907_, 0, v_toSeq_894_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 4, v___f_905_);
lean_ctor_set(v___x_898_, 3, v___f_906_);
lean_ctor_set(v___x_898_, 2, v___f_907_);
lean_ctor_set(v___x_898_, 1, v___f_900_);
lean_ctor_set(v___x_898_, 0, v___x_904_);
v___x_909_ = v___x_898_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v___x_904_);
lean_ctor_set(v_reuseFailAlloc_936_, 1, v___f_900_);
lean_ctor_set(v_reuseFailAlloc_936_, 2, v___f_907_);
lean_ctor_set(v_reuseFailAlloc_936_, 3, v___f_906_);
lean_ctor_set(v_reuseFailAlloc_936_, 4, v___f_905_);
v___x_909_ = v_reuseFailAlloc_936_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
lean_object* v___x_911_; 
if (v_isShared_892_ == 0)
{
lean_ctor_set(v___x_891_, 1, v___f_901_);
lean_ctor_set(v___x_891_, 0, v___x_909_);
v___x_911_ = v___x_891_;
goto v_reusejp_910_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v___x_909_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v___f_901_);
v___x_911_ = v_reuseFailAlloc_935_;
goto v_reusejp_910_;
}
v_reusejp_910_:
{
lean_object* v___x_912_; lean_object* v___x_913_; uint8_t v___x_914_; 
v___x_912_ = lean_array_get_size(v_acc_866_);
v___x_913_ = lean_array_get_size(v_declInfos_863_);
v___x_914_ = lean_nat_dec_lt(v___x_912_, v___x_913_);
if (v___x_914_ == 0)
{
lean_object* v___x_915_; 
lean_dec_ref(v___x_911_);
lean_dec_ref(v_declInfos_863_);
lean_inc(v___y_870_);
lean_inc_ref(v___y_869_);
lean_inc(v___y_868_);
lean_inc_ref(v___y_867_);
v___x_915_ = lean_apply_6(v_k_864_, v_acc_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, lean_box(0));
return v___x_915_;
}
else
{
lean_object* v___x_916_; uint8_t v___x_917_; lean_object* v___x_918_; lean_object* v___f_919_; lean_object* v___f_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v_snd_925_; lean_object* v_fst_926_; lean_object* v_fst_927_; lean_object* v_snd_928_; lean_object* v___x_929_; lean_object* v___f_930_; lean_object* v___x_931_; 
v___x_916_ = lean_box(0);
v___x_917_ = 0;
v___x_918_ = l_Lean_instInhabitedExpr;
v___f_919_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed), 8, 2);
lean_closure_set(v___f_919_, 0, v___x_911_);
lean_closure_set(v___f_919_, 1, v___x_918_);
v___f_920_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_920_, 0, v___f_919_);
v___x_921_ = lean_box(v___x_917_);
v___x_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_922_, 0, v___x_921_);
lean_ctor_set(v___x_922_, 1, v___f_920_);
v___x_923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_916_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v___x_924_ = lean_array_get(v___x_923_, v_declInfos_863_, v___x_912_);
lean_dec_ref_known(v___x_923_, 2);
v_snd_925_ = lean_ctor_get(v___x_924_, 1);
lean_inc(v_snd_925_);
v_fst_926_ = lean_ctor_get(v___x_924_, 0);
lean_inc(v_fst_926_);
lean_dec(v___x_924_);
v_fst_927_ = lean_ctor_get(v_snd_925_, 0);
lean_inc(v_fst_927_);
v_snd_928_ = lean_ctor_get(v_snd_925_, 1);
lean_inc(v_snd_928_);
lean_dec(v_snd_925_);
v___x_929_ = lean_box(v_kind_865_);
lean_inc_ref(v_acc_866_);
v___f_930_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1___boxed), 10, 4);
lean_closure_set(v___f_930_, 0, v_acc_866_);
lean_closure_set(v___f_930_, 1, v_declInfos_863_);
lean_closure_set(v___f_930_, 2, v_k_864_);
lean_closure_set(v___f_930_, 3, v___x_929_);
lean_inc(v___y_870_);
lean_inc_ref(v___y_869_);
lean_inc(v___y_868_);
lean_inc_ref(v___y_867_);
v___x_931_ = lean_apply_6(v_snd_928_, v_acc_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_, lean_box(0));
if (lean_ptr_tag(v___x_931_) == 0)
{
lean_object* v_a_932_; uint8_t v___x_933_; lean_object* v___x_934_; 
v_a_932_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_a_932_);
lean_dec_ref_known(v___x_931_, 1);
v___x_933_ = lean_unbox(v_fst_927_);
lean_dec(v_fst_927_);
v___x_934_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_fst_926_, v___x_933_, v_a_932_, v___f_930_, v_kind_865_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
return v___x_934_;
}
else
{
lean_dec_ref(v___f_930_);
lean_dec(v_fst_927_);
lean_dec(v_fst_926_);
return v___x_931_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1(lean_object* v_acc_941_, lean_object* v_declInfos_942_, lean_object* v_k_943_, uint8_t v_kind_944_, lean_object* v_x_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_951_ = lean_array_push(v_acc_941_, v_x_945_);
v___x_952_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_942_, v_k_943_, v_kind_944_, v___x_951_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
return v___x_952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___boxed(lean_object* v_declInfos_953_, lean_object* v_k_954_, lean_object* v_kind_955_, lean_object* v_acc_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
uint8_t v_kind_boxed_962_; lean_object* v_res_963_; 
v_kind_boxed_962_ = lean_unbox(v_kind_955_);
v_res_963_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_953_, v_k_954_, v_kind_boxed_962_, v_acc_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(lean_object* v_declInfos_964_, lean_object* v_k_965_, uint8_t v_kind_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_972_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
v___x_973_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_964_, v_k_965_, v_kind_966_, v___x_972_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___boxed(lean_object* v_declInfos_974_, lean_object* v_k_975_, lean_object* v_kind_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_){
_start:
{
uint8_t v_kind_boxed_982_; lean_object* v_res_983_; 
v_kind_boxed_982_ = lean_unbox(v_kind_976_);
v_res_983_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(v_declInfos_974_, v_k_975_, v_kind_boxed_982_, v___y_977_, v___y_978_, v___y_979_, v___y_980_);
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(size_t v_sz_984_, size_t v_i_985_, lean_object* v_bs_986_){
_start:
{
uint8_t v___x_987_; 
v___x_987_ = lean_usize_dec_lt(v_i_985_, v_sz_984_);
if (v___x_987_ == 0)
{
return v_bs_986_;
}
else
{
lean_object* v_v_988_; lean_object* v_fst_989_; lean_object* v_snd_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1006_; 
v_v_988_ = lean_array_uget(v_bs_986_, v_i_985_);
v_fst_989_ = lean_ctor_get(v_v_988_, 0);
v_snd_990_ = lean_ctor_get(v_v_988_, 1);
v_isSharedCheck_1006_ = !lean_is_exclusive(v_v_988_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_992_ = v_v_988_;
v_isShared_993_ = v_isSharedCheck_1006_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_snd_990_);
lean_inc(v_fst_989_);
lean_dec(v_v_988_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1006_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_994_; lean_object* v_bs_x27_995_; uint8_t v___x_996_; lean_object* v___x_997_; lean_object* v___x_999_; 
v___x_994_ = lean_unsigned_to_nat(0u);
v_bs_x27_995_ = lean_array_uset(v_bs_986_, v_i_985_, v___x_994_);
v___x_996_ = 0;
v___x_997_ = lean_box(v___x_996_);
if (v_isShared_993_ == 0)
{
lean_ctor_set(v___x_992_, 0, v___x_997_);
v___x_999_ = v___x_992_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v___x_997_);
lean_ctor_set(v_reuseFailAlloc_1005_, 1, v_snd_990_);
v___x_999_ = v_reuseFailAlloc_1005_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
lean_object* v___x_1000_; size_t v___x_1001_; size_t v___x_1002_; lean_object* v___x_1003_; 
v___x_1000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1000_, 0, v_fst_989_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v___x_1001_ = ((size_t)1ULL);
v___x_1002_ = lean_usize_add(v_i_985_, v___x_1001_);
v___x_1003_ = lean_array_uset(v_bs_x27_995_, v_i_985_, v___x_1000_);
v_i_985_ = v___x_1002_;
v_bs_986_ = v___x_1003_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16___boxed(lean_object* v_sz_1007_, lean_object* v_i_1008_, lean_object* v_bs_1009_){
_start:
{
size_t v_sz_boxed_1010_; size_t v_i_boxed_1011_; lean_object* v_res_1012_; 
v_sz_boxed_1010_ = lean_unbox_usize(v_sz_1007_);
lean_dec(v_sz_1007_);
v_i_boxed_1011_ = lean_unbox_usize(v_i_1008_);
lean_dec(v_i_1008_);
v_res_1012_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_boxed_1010_, v_i_boxed_1011_, v_bs_1009_);
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(lean_object* v_declInfos_1013_, lean_object* v_k_1014_, uint8_t v_kind_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
size_t v_sz_1021_; size_t v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v_sz_1021_ = lean_array_size(v_declInfos_1013_);
v___x_1022_ = ((size_t)0ULL);
v___x_1023_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_1021_, v___x_1022_, v_declInfos_1013_);
v___x_1024_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(v___x_1023_, v_k_1014_, v_kind_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9___boxed(lean_object* v_declInfos_1025_, lean_object* v_k_1026_, lean_object* v_kind_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_){
_start:
{
uint8_t v_kind_boxed_1033_; lean_object* v_res_1034_; 
v_kind_boxed_1033_ = lean_unbox(v_kind_1027_);
v_res_1034_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(v_declInfos_1025_, v_k_1026_, v_kind_boxed_1033_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(lean_object* v_declInfos_1035_, lean_object* v_k_1036_, uint8_t v_kind_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
size_t v_sz_1043_; size_t v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
v_sz_1043_ = lean_array_size(v_declInfos_1035_);
v___x_1044_ = ((size_t)0ULL);
v___x_1045_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_1043_, v___x_1044_, v_declInfos_1035_);
v___x_1046_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(v___x_1045_, v_k_1036_, v_kind_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_);
return v___x_1046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7___boxed(lean_object* v_declInfos_1047_, lean_object* v_k_1048_, lean_object* v_kind_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
uint8_t v_kind_boxed_1055_; lean_object* v_res_1056_; 
v_kind_boxed_1055_ = lean_unbox(v_kind_1049_);
v_res_1056_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(v_declInfos_1047_, v_k_1048_, v_kind_boxed_1055_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_);
lean_dec(v___y_1053_);
lean_dec_ref(v___y_1052_);
lean_dec(v___y_1051_);
lean_dec_ref(v___y_1050_);
return v_res_1056_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(lean_object* v___x_1058_, lean_object* v___x_1059_, lean_object* v___x_1060_, lean_object* v_motive_1061_, lean_object* v_zs1_1062_, uint8_t v___x_1063_, uint8_t v___x_1064_, uint8_t v___x_1065_, lean_object* v_v_1066_, lean_object* v___x_1067_, lean_object* v___x_1068_, lean_object* v_zs2_1069_, lean_object* v_ctorRet2_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
lean_object* v___y_1077_; lean_object* v___y_1078_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v___x_1081_ = l_Lean_mkAppN(v___x_1058_, v_zs2_1069_);
v___x_1082_ = lean_whnf(v_ctorRet2_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
if (lean_ptr_tag(v___x_1082_) == 0)
{
lean_object* v_a_1083_; lean_object* v___y_1085_; uint8_t v___x_1113_; 
v_a_1083_ = lean_ctor_get(v___x_1082_, 0);
lean_inc(v_a_1083_);
lean_dec_ref_known(v___x_1082_, 1);
v___x_1113_ = l_Lean_Expr_isApp(v_a_1083_);
if (v___x_1113_ == 0)
{
lean_object* v___x_1114_; 
lean_dec(v_a_1083_);
v___x_1114_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
v___y_1085_ = v___x_1114_;
goto v___jp_1084_;
}
else
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1115_ = l_Lean_Expr_getAppNumArgs(v_a_1083_);
v___x_1116_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1115_, v_a_1083_);
lean_dec(v_a_1083_);
lean_dec(v___x_1115_);
v___y_1085_ = v___x_1116_;
goto v___jp_1084_;
}
v___jp_1084_:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1086_ = lean_array_get_size(v___y_1085_);
v___x_1087_ = l_Array_toSubarray___redArg(v___y_1085_, v___x_1059_, v___x_1086_);
v___x_1088_ = l_Subarray_copy___redArg(v___x_1087_);
v___x_1089_ = lean_array_push(v___x_1088_, v___x_1081_);
v___x_1090_ = l_Array_append___redArg(v___x_1060_, v___x_1089_);
lean_dec_ref(v___x_1089_);
v___x_1091_ = l_Lean_mkAppN(v_motive_1061_, v___x_1090_);
lean_dec_ref(v___x_1090_);
v___x_1092_ = l_Array_append___redArg(v_zs1_1062_, v_zs2_1069_);
v___x_1093_ = l_Lean_Meta_mkForallFVars(v___x_1092_, v___x_1091_, v___x_1063_, v___x_1064_, v___x_1064_, v___x_1065_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
lean_dec_ref(v___x_1092_);
if (lean_ptr_tag(v___x_1093_) == 0)
{
if (lean_obj_tag(v_v_1066_) == 1)
{
lean_object* v_a_1094_; lean_object* v_str_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v_a_1094_ = lean_ctor_get(v___x_1093_, 0);
lean_inc(v_a_1094_);
lean_dec_ref_known(v___x_1093_, 1);
v_str_1095_ = lean_ctor_get(v_v_1066_, 1);
lean_inc_ref(v_str_1095_);
lean_dec_ref_known(v_v_1066_, 2);
v___x_1096_ = lean_box(0);
v___x_1097_ = l_Lean_Name_str___override(v___x_1096_, v_str_1095_);
v___y_1077_ = v_a_1094_;
v___y_1078_ = v___x_1097_;
goto v___jp_1076_;
}
else
{
lean_object* v_a_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
lean_dec(v_v_1066_);
v_a_1098_ = lean_ctor_get(v___x_1093_, 0);
lean_inc(v_a_1098_);
lean_dec_ref_known(v___x_1093_, 1);
v___x_1099_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0));
v___x_1100_ = lean_nat_add(v___x_1067_, v___x_1068_);
v___x_1101_ = l_Nat_reprFast(v___x_1100_);
lean_dec(v___x_1100_);
v___x_1102_ = lean_string_append(v___x_1099_, v___x_1101_);
lean_dec_ref(v___x_1101_);
v___x_1103_ = lean_box(0);
v___x_1104_ = l_Lean_Name_str___override(v___x_1103_, v___x_1102_);
v___y_1077_ = v_a_1098_;
v___y_1078_ = v___x_1104_;
goto v___jp_1076_;
}
}
else
{
lean_object* v_a_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1112_; 
lean_dec(v_v_1066_);
v_a_1105_ = lean_ctor_get(v___x_1093_, 0);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1093_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1107_ = v___x_1093_;
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_a_1105_);
lean_dec(v___x_1093_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1112_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1110_; 
if (v_isShared_1108_ == 0)
{
v___x_1110_ = v___x_1107_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v_a_1105_);
v___x_1110_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
return v___x_1110_;
}
}
}
}
}
else
{
lean_object* v_a_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1124_; 
lean_dec_ref(v___x_1081_);
lean_dec(v_v_1066_);
lean_dec_ref(v_zs1_1062_);
lean_dec_ref(v_motive_1061_);
lean_dec_ref(v___x_1060_);
lean_dec(v___x_1059_);
v_a_1117_ = lean_ctor_get(v___x_1082_, 0);
v_isSharedCheck_1124_ = !lean_is_exclusive(v___x_1082_);
if (v_isSharedCheck_1124_ == 0)
{
v___x_1119_ = v___x_1082_;
v_isShared_1120_ = v_isSharedCheck_1124_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_a_1117_);
lean_dec(v___x_1082_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1124_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v___x_1122_; 
if (v_isShared_1120_ == 0)
{
v___x_1122_ = v___x_1119_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v_a_1117_);
v___x_1122_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
return v___x_1122_;
}
}
}
v___jp_1076_:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1079_, 0, v___y_1078_);
lean_ctor_set(v___x_1079_, 1, v___y_1077_);
v___x_1080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1079_);
return v___x_1080_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_1125_ = _args[0];
lean_object* v___x_1126_ = _args[1];
lean_object* v___x_1127_ = _args[2];
lean_object* v_motive_1128_ = _args[3];
lean_object* v_zs1_1129_ = _args[4];
lean_object* v___x_1130_ = _args[5];
lean_object* v___x_1131_ = _args[6];
lean_object* v___x_1132_ = _args[7];
lean_object* v_v_1133_ = _args[8];
lean_object* v___x_1134_ = _args[9];
lean_object* v___x_1135_ = _args[10];
lean_object* v_zs2_1136_ = _args[11];
lean_object* v_ctorRet2_1137_ = _args[12];
lean_object* v___y_1138_ = _args[13];
lean_object* v___y_1139_ = _args[14];
lean_object* v___y_1140_ = _args[15];
lean_object* v___y_1141_ = _args[16];
lean_object* v___y_1142_ = _args[17];
_start:
{
uint8_t v___x_21256__boxed_1143_; uint8_t v___x_21257__boxed_1144_; uint8_t v___x_21258__boxed_1145_; lean_object* v_res_1146_; 
v___x_21256__boxed_1143_ = lean_unbox(v___x_1130_);
v___x_21257__boxed_1144_ = lean_unbox(v___x_1131_);
v___x_21258__boxed_1145_ = lean_unbox(v___x_1132_);
v_res_1146_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(v___x_1125_, v___x_1126_, v___x_1127_, v_motive_1128_, v_zs1_1129_, v___x_21256__boxed_1143_, v___x_21257__boxed_1144_, v___x_21258__boxed_1145_, v_v_1133_, v___x_1134_, v___x_1135_, v_zs2_1136_, v_ctorRet2_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec_ref(v_zs2_1136_);
lean_dec(v___x_1135_);
lean_dec(v___x_1134_);
return v_res_1146_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(lean_object* v___x_1147_, lean_object* v___x_1148_, lean_object* v_motive_1149_, uint8_t v___x_1150_, uint8_t v___x_1151_, uint8_t v___x_1152_, lean_object* v_v_1153_, lean_object* v___x_1154_, lean_object* v___x_1155_, lean_object* v_a_1156_, lean_object* v_zs1_1157_, lean_object* v_ctorRet1_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; 
lean_inc_ref(v___x_1147_);
v___x_1164_ = l_Lean_mkAppN(v___x_1147_, v_zs1_1157_);
v___x_1165_ = lean_whnf(v_ctorRet1_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
if (lean_ptr_tag(v___x_1165_) == 0)
{
lean_object* v_a_1166_; lean_object* v___y_1168_; uint8_t v___x_1178_; 
v_a_1166_ = lean_ctor_get(v___x_1165_, 0);
lean_inc(v_a_1166_);
lean_dec_ref_known(v___x_1165_, 1);
v___x_1178_ = l_Lean_Expr_isApp(v_a_1166_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; 
lean_dec(v_a_1166_);
v___x_1179_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
v___y_1168_ = v___x_1179_;
goto v___jp_1167_;
}
else
{
lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1180_ = l_Lean_Expr_getAppNumArgs(v_a_1166_);
v___x_1181_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1180_, v_a_1166_);
lean_dec(v_a_1166_);
lean_dec(v___x_1180_);
v___y_1168_ = v___x_1181_;
goto v___jp_1167_;
}
v___jp_1167_:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___f_1176_; lean_object* v___x_1177_; 
v___x_1169_ = lean_array_get_size(v___y_1168_);
lean_inc(v___x_1148_);
v___x_1170_ = l_Array_toSubarray___redArg(v___y_1168_, v___x_1148_, v___x_1169_);
v___x_1171_ = l_Subarray_copy___redArg(v___x_1170_);
v___x_1172_ = lean_array_push(v___x_1171_, v___x_1164_);
v___x_1173_ = lean_box(v___x_1150_);
v___x_1174_ = lean_box(v___x_1151_);
v___x_1175_ = lean_box(v___x_1152_);
v___f_1176_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed), 18, 11);
lean_closure_set(v___f_1176_, 0, v___x_1147_);
lean_closure_set(v___f_1176_, 1, v___x_1148_);
lean_closure_set(v___f_1176_, 2, v___x_1172_);
lean_closure_set(v___f_1176_, 3, v_motive_1149_);
lean_closure_set(v___f_1176_, 4, v_zs1_1157_);
lean_closure_set(v___f_1176_, 5, v___x_1173_);
lean_closure_set(v___f_1176_, 6, v___x_1174_);
lean_closure_set(v___f_1176_, 7, v___x_1175_);
lean_closure_set(v___f_1176_, 8, v_v_1153_);
lean_closure_set(v___f_1176_, 9, v___x_1154_);
lean_closure_set(v___f_1176_, 10, v___x_1155_);
v___x_1177_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_1156_, v___f_1176_, v___x_1150_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
return v___x_1177_;
}
}
else
{
lean_object* v_a_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1189_; 
lean_dec_ref(v___x_1164_);
lean_dec_ref(v_zs1_1157_);
lean_dec_ref(v_a_1156_);
lean_dec(v___x_1155_);
lean_dec(v___x_1154_);
lean_dec(v_v_1153_);
lean_dec_ref(v_motive_1149_);
lean_dec(v___x_1148_);
lean_dec_ref(v___x_1147_);
v_a_1182_ = lean_ctor_get(v___x_1165_, 0);
v_isSharedCheck_1189_ = !lean_is_exclusive(v___x_1165_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1184_ = v___x_1165_;
v_isShared_1185_ = v_isSharedCheck_1189_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_a_1182_);
lean_dec(v___x_1165_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1189_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1187_; 
if (v_isShared_1185_ == 0)
{
v___x_1187_ = v___x_1184_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v_a_1182_);
v___x_1187_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
return v___x_1187_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_1190_ = _args[0];
lean_object* v___x_1191_ = _args[1];
lean_object* v_motive_1192_ = _args[2];
lean_object* v___x_1193_ = _args[3];
lean_object* v___x_1194_ = _args[4];
lean_object* v___x_1195_ = _args[5];
lean_object* v_v_1196_ = _args[6];
lean_object* v___x_1197_ = _args[7];
lean_object* v___x_1198_ = _args[8];
lean_object* v_a_1199_ = _args[9];
lean_object* v_zs1_1200_ = _args[10];
lean_object* v_ctorRet1_1201_ = _args[11];
lean_object* v___y_1202_ = _args[12];
lean_object* v___y_1203_ = _args[13];
lean_object* v___y_1204_ = _args[14];
lean_object* v___y_1205_ = _args[15];
lean_object* v___y_1206_ = _args[16];
_start:
{
uint8_t v___x_21396__boxed_1207_; uint8_t v___x_21397__boxed_1208_; uint8_t v___x_21398__boxed_1209_; lean_object* v_res_1210_; 
v___x_21396__boxed_1207_ = lean_unbox(v___x_1193_);
v___x_21397__boxed_1208_ = lean_unbox(v___x_1194_);
v___x_21398__boxed_1209_ = lean_unbox(v___x_1195_);
v_res_1210_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(v___x_1190_, v___x_1191_, v_motive_1192_, v___x_21396__boxed_1207_, v___x_21397__boxed_1208_, v___x_21398__boxed_1209_, v_v_1196_, v___x_1197_, v___x_1198_, v_a_1199_, v_zs1_1200_, v_ctorRet1_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1204_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
return v_res_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(lean_object* v_tail_1211_, lean_object* v_params_1212_, lean_object* v___x_1213_, lean_object* v_motive_1214_, size_t v_sz_1215_, size_t v_i_1216_, lean_object* v_bs_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
uint8_t v___x_1223_; 
v___x_1223_ = lean_usize_dec_lt(v_i_1216_, v_sz_1215_);
if (v___x_1223_ == 0)
{
lean_object* v___x_1224_; 
lean_dec_ref(v_motive_1214_);
lean_dec(v___x_1213_);
lean_dec(v_tail_1211_);
v___x_1224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1224_, 0, v_bs_1217_);
return v___x_1224_;
}
else
{
uint8_t v___x_1225_; uint8_t v___x_1226_; lean_object* v___x_1227_; lean_object* v_v_1228_; lean_object* v___x_1229_; lean_object* v_bs_x27_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1225_ = 0;
v___x_1226_ = 1;
v___x_1227_ = lean_unsigned_to_nat(1u);
v_v_1228_ = lean_array_uget(v_bs_1217_, v_i_1216_);
v___x_1229_ = lean_unsigned_to_nat(0u);
v_bs_x27_1230_ = lean_array_uset(v_bs_1217_, v_i_1216_, v___x_1229_);
v___x_1231_ = lean_usize_to_nat(v_i_1216_);
lean_inc(v_tail_1211_);
lean_inc(v_v_1228_);
v___x_1232_ = l_Lean_mkConst(v_v_1228_, v_tail_1211_);
v___x_1233_ = l_Lean_mkAppN(v___x_1232_, v_params_1212_);
lean_inc_ref(v___x_1233_);
v___x_1234_ = lean_infer_type(v___x_1233_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
if (lean_ptr_tag(v___x_1234_) == 0)
{
lean_object* v_a_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___f_1239_; lean_object* v___x_1240_; 
v_a_1235_ = lean_ctor_get(v___x_1234_, 0);
lean_inc_n(v_a_1235_, 2);
lean_dec_ref_known(v___x_1234_, 1);
v___x_1236_ = lean_box(v___x_1225_);
v___x_1237_ = lean_box(v___x_1223_);
v___x_1238_ = lean_box(v___x_1226_);
lean_inc_ref(v_motive_1214_);
lean_inc(v___x_1213_);
v___f_1239_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed), 17, 10);
lean_closure_set(v___f_1239_, 0, v___x_1233_);
lean_closure_set(v___f_1239_, 1, v___x_1213_);
lean_closure_set(v___f_1239_, 2, v_motive_1214_);
lean_closure_set(v___f_1239_, 3, v___x_1236_);
lean_closure_set(v___f_1239_, 4, v___x_1237_);
lean_closure_set(v___f_1239_, 5, v___x_1238_);
lean_closure_set(v___f_1239_, 6, v_v_1228_);
lean_closure_set(v___f_1239_, 7, v___x_1231_);
lean_closure_set(v___f_1239_, 8, v___x_1227_);
lean_closure_set(v___f_1239_, 9, v_a_1235_);
v___x_1240_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_1235_, v___f_1239_, v___x_1225_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_);
if (lean_ptr_tag(v___x_1240_) == 0)
{
lean_object* v_a_1241_; size_t v___x_1242_; size_t v___x_1243_; lean_object* v___x_1244_; 
v_a_1241_ = lean_ctor_get(v___x_1240_, 0);
lean_inc(v_a_1241_);
lean_dec_ref_known(v___x_1240_, 1);
v___x_1242_ = ((size_t)1ULL);
v___x_1243_ = lean_usize_add(v_i_1216_, v___x_1242_);
v___x_1244_ = lean_array_uset(v_bs_x27_1230_, v_i_1216_, v_a_1241_);
v_i_1216_ = v___x_1243_;
v_bs_1217_ = v___x_1244_;
goto _start;
}
else
{
lean_object* v_a_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1253_; 
lean_dec_ref(v_bs_x27_1230_);
lean_dec_ref(v_motive_1214_);
lean_dec(v___x_1213_);
lean_dec(v_tail_1211_);
v_a_1246_ = lean_ctor_get(v___x_1240_, 0);
v_isSharedCheck_1253_ = !lean_is_exclusive(v___x_1240_);
if (v_isSharedCheck_1253_ == 0)
{
v___x_1248_ = v___x_1240_;
v_isShared_1249_ = v_isSharedCheck_1253_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_a_1246_);
lean_dec(v___x_1240_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1253_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v___x_1251_; 
if (v_isShared_1249_ == 0)
{
v___x_1251_ = v___x_1248_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v_a_1246_);
v___x_1251_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1250_;
}
v_reusejp_1250_:
{
return v___x_1251_;
}
}
}
}
else
{
lean_object* v_a_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1261_; 
lean_dec_ref(v___x_1233_);
lean_dec(v___x_1231_);
lean_dec_ref(v_bs_x27_1230_);
lean_dec(v_v_1228_);
lean_dec_ref(v_motive_1214_);
lean_dec(v___x_1213_);
lean_dec(v_tail_1211_);
v_a_1254_ = lean_ctor_get(v___x_1234_, 0);
v_isSharedCheck_1261_ = !lean_is_exclusive(v___x_1234_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1256_ = v___x_1234_;
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_a_1254_);
lean_dec(v___x_1234_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1259_; 
if (v_isShared_1257_ == 0)
{
v___x_1259_ = v___x_1256_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_a_1254_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
return v___x_1259_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___boxed(lean_object* v_tail_1262_, lean_object* v_params_1263_, lean_object* v___x_1264_, lean_object* v_motive_1265_, lean_object* v_sz_1266_, lean_object* v_i_1267_, lean_object* v_bs_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_){
_start:
{
size_t v_sz_boxed_1274_; size_t v_i_boxed_1275_; lean_object* v_res_1276_; 
v_sz_boxed_1274_ = lean_unbox_usize(v_sz_1266_);
lean_dec(v_sz_1266_);
v_i_boxed_1275_ = lean_unbox_usize(v_i_1267_);
lean_dec(v_i_1267_);
v_res_1276_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_1262_, v_params_1263_, v___x_1264_, v_motive_1265_, v_sz_boxed_1274_, v_i_boxed_1275_, v_bs_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_);
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
lean_dec(v___y_1270_);
lean_dec_ref(v___y_1269_);
lean_dec_ref(v_params_1263_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2(lean_object* v_ctors_1277_, lean_object* v_indName_1278_, lean_object* v_tail_1279_, lean_object* v_params_1280_, lean_object* v_ism1_1281_, lean_object* v_ism2_1282_, lean_object* v___x_1283_, uint8_t v___x_1284_, uint8_t v___x_1285_, uint8_t v___x_1286_, lean_object* v_name_1287_, lean_object* v___x_1288_, lean_object* v_numParams_1289_, lean_object* v_val_1290_, lean_object* v___x_1291_, lean_object* v___x_1292_, lean_object* v_motive_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_){
_start:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___f_1303_; size_t v_sz_1304_; size_t v___x_1305_; lean_object* v___x_1306_; 
v___x_1299_ = lean_array_mk(v_ctors_1277_);
v___x_1300_ = lean_box(v___x_1284_);
v___x_1301_ = lean_box(v___x_1285_);
v___x_1302_ = lean_box(v___x_1286_);
lean_inc(v_numParams_1289_);
lean_inc_ref(v___x_1299_);
lean_inc_ref(v_motive_1293_);
lean_inc_ref(v_params_1280_);
lean_inc(v_tail_1279_);
v___f_1303_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__1___boxed), 23, 17);
lean_closure_set(v___f_1303_, 0, v_indName_1278_);
lean_closure_set(v___f_1303_, 1, v_tail_1279_);
lean_closure_set(v___f_1303_, 2, v_params_1280_);
lean_closure_set(v___f_1303_, 3, v_ism1_1281_);
lean_closure_set(v___f_1303_, 4, v_ism2_1282_);
lean_closure_set(v___f_1303_, 5, v_motive_1293_);
lean_closure_set(v___f_1303_, 6, v___x_1283_);
lean_closure_set(v___f_1303_, 7, v___x_1300_);
lean_closure_set(v___f_1303_, 8, v___x_1301_);
lean_closure_set(v___f_1303_, 9, v___x_1302_);
lean_closure_set(v___f_1303_, 10, v_name_1287_);
lean_closure_set(v___f_1303_, 11, v___x_1288_);
lean_closure_set(v___f_1303_, 12, v___x_1299_);
lean_closure_set(v___f_1303_, 13, v_numParams_1289_);
lean_closure_set(v___f_1303_, 14, v_val_1290_);
lean_closure_set(v___f_1303_, 15, v___x_1291_);
lean_closure_set(v___f_1303_, 16, v___x_1292_);
v_sz_1304_ = lean_array_size(v___x_1299_);
v___x_1305_ = ((size_t)0ULL);
v___x_1306_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_1279_, v_params_1280_, v_numParams_1289_, v_motive_1293_, v_sz_1304_, v___x_1305_, v___x_1299_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
lean_dec_ref(v_params_1280_);
if (lean_ptr_tag(v___x_1306_) == 0)
{
lean_object* v_a_1307_; uint8_t v___x_1308_; lean_object* v___x_1309_; 
v_a_1307_ = lean_ctor_get(v___x_1306_, 0);
lean_inc(v_a_1307_);
lean_dec_ref_known(v___x_1306_, 1);
v___x_1308_ = 0;
v___x_1309_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(v_a_1307_, v___f_1303_, v___x_1308_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_);
return v___x_1309_;
}
else
{
lean_object* v_a_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1317_; 
lean_dec_ref(v___f_1303_);
v_a_1310_ = lean_ctor_get(v___x_1306_, 0);
v_isSharedCheck_1317_ = !lean_is_exclusive(v___x_1306_);
if (v_isSharedCheck_1317_ == 0)
{
v___x_1312_ = v___x_1306_;
v_isShared_1313_ = v_isSharedCheck_1317_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_a_1310_);
lean_dec(v___x_1306_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1317_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v___x_1315_; 
if (v_isShared_1313_ == 0)
{
v___x_1315_ = v___x_1312_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_a_1310_);
v___x_1315_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
return v___x_1315_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2___boxed(lean_object** _args){
lean_object* v_ctors_1318_ = _args[0];
lean_object* v_indName_1319_ = _args[1];
lean_object* v_tail_1320_ = _args[2];
lean_object* v_params_1321_ = _args[3];
lean_object* v_ism1_1322_ = _args[4];
lean_object* v_ism2_1323_ = _args[5];
lean_object* v___x_1324_ = _args[6];
lean_object* v___x_1325_ = _args[7];
lean_object* v___x_1326_ = _args[8];
lean_object* v___x_1327_ = _args[9];
lean_object* v_name_1328_ = _args[10];
lean_object* v___x_1329_ = _args[11];
lean_object* v_numParams_1330_ = _args[12];
lean_object* v_val_1331_ = _args[13];
lean_object* v___x_1332_ = _args[14];
lean_object* v___x_1333_ = _args[15];
lean_object* v_motive_1334_ = _args[16];
lean_object* v___y_1335_ = _args[17];
lean_object* v___y_1336_ = _args[18];
lean_object* v___y_1337_ = _args[19];
lean_object* v___y_1338_ = _args[20];
lean_object* v___y_1339_ = _args[21];
_start:
{
uint8_t v___x_21583__boxed_1340_; uint8_t v___x_21584__boxed_1341_; uint8_t v___x_21585__boxed_1342_; lean_object* v_res_1343_; 
v___x_21583__boxed_1340_ = lean_unbox(v___x_1325_);
v___x_21584__boxed_1341_ = lean_unbox(v___x_1326_);
v___x_21585__boxed_1342_ = lean_unbox(v___x_1327_);
v_res_1343_ = l_Lean_mkCasesOnSameCtorHet___lam__2(v_ctors_1318_, v_indName_1319_, v_tail_1320_, v_params_1321_, v_ism1_1322_, v_ism2_1323_, v___x_1324_, v___x_21583__boxed_1340_, v___x_21584__boxed_1341_, v___x_21585__boxed_1342_, v_name_1328_, v___x_1329_, v_numParams_1330_, v_val_1331_, v___x_1332_, v___x_1333_, v_motive_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
return v_res_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3(lean_object* v_ism1_1347_, lean_object* v_head_1348_, lean_object* v_ctors_1349_, lean_object* v_indName_1350_, lean_object* v_tail_1351_, lean_object* v_params_1352_, lean_object* v_name_1353_, lean_object* v___x_1354_, lean_object* v_numParams_1355_, lean_object* v_val_1356_, lean_object* v___x_1357_, lean_object* v___x_1358_, lean_object* v_ism2_1359_, lean_object* v_x_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_){
_start:
{
lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; uint8_t v___x_1369_; uint8_t v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___f_1374_; lean_object* v___x_1375_; 
lean_inc_ref(v_ism1_1347_);
v___x_1366_ = l_Array_append___redArg(v_ism1_1347_, v_ism2_1359_);
v___x_1367_ = l_Lean_mkSort(v_head_1348_);
v___x_1368_ = 0;
v___x_1369_ = 1;
v___x_1370_ = 1;
v___x_1371_ = lean_box(v___x_1368_);
v___x_1372_ = lean_box(v___x_1369_);
v___x_1373_ = lean_box(v___x_1370_);
lean_inc_ref(v___x_1366_);
v___f_1374_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__2___boxed), 22, 16);
lean_closure_set(v___f_1374_, 0, v_ctors_1349_);
lean_closure_set(v___f_1374_, 1, v_indName_1350_);
lean_closure_set(v___f_1374_, 2, v_tail_1351_);
lean_closure_set(v___f_1374_, 3, v_params_1352_);
lean_closure_set(v___f_1374_, 4, v_ism1_1347_);
lean_closure_set(v___f_1374_, 5, v_ism2_1359_);
lean_closure_set(v___f_1374_, 6, v___x_1366_);
lean_closure_set(v___f_1374_, 7, v___x_1371_);
lean_closure_set(v___f_1374_, 8, v___x_1372_);
lean_closure_set(v___f_1374_, 9, v___x_1373_);
lean_closure_set(v___f_1374_, 10, v_name_1353_);
lean_closure_set(v___f_1374_, 11, v___x_1354_);
lean_closure_set(v___f_1374_, 12, v_numParams_1355_);
lean_closure_set(v___f_1374_, 13, v_val_1356_);
lean_closure_set(v___f_1374_, 14, v___x_1357_);
lean_closure_set(v___f_1374_, 15, v___x_1358_);
v___x_1375_ = l_Lean_Meta_mkForallFVars(v___x_1366_, v___x_1367_, v___x_1368_, v___x_1369_, v___x_1369_, v___x_1370_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
lean_dec_ref(v___x_1366_);
if (lean_ptr_tag(v___x_1375_) == 0)
{
lean_object* v_a_1376_; lean_object* v___x_1377_; uint8_t v___x_1378_; lean_object* v___x_1379_; 
v_a_1376_ = lean_ctor_get(v___x_1375_, 0);
lean_inc(v_a_1376_);
lean_dec_ref_known(v___x_1375_, 1);
v___x_1377_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1));
v___x_1378_ = 0;
v___x_1379_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v___x_1377_, v___x_1370_, v_a_1376_, v___f_1374_, v___x_1378_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
return v___x_1379_;
}
else
{
lean_dec_ref(v___f_1374_);
return v___x_1375_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___boxed(lean_object** _args){
lean_object* v_ism1_1380_ = _args[0];
lean_object* v_head_1381_ = _args[1];
lean_object* v_ctors_1382_ = _args[2];
lean_object* v_indName_1383_ = _args[3];
lean_object* v_tail_1384_ = _args[4];
lean_object* v_params_1385_ = _args[5];
lean_object* v_name_1386_ = _args[6];
lean_object* v___x_1387_ = _args[7];
lean_object* v_numParams_1388_ = _args[8];
lean_object* v_val_1389_ = _args[9];
lean_object* v___x_1390_ = _args[10];
lean_object* v___x_1391_ = _args[11];
lean_object* v_ism2_1392_ = _args[12];
lean_object* v_x_1393_ = _args[13];
lean_object* v___y_1394_ = _args[14];
lean_object* v___y_1395_ = _args[15];
lean_object* v___y_1396_ = _args[16];
lean_object* v___y_1397_ = _args[17];
lean_object* v___y_1398_ = _args[18];
_start:
{
lean_object* v_res_1399_; 
v_res_1399_ = l_Lean_mkCasesOnSameCtorHet___lam__3(v_ism1_1380_, v_head_1381_, v_ctors_1382_, v_indName_1383_, v_tail_1384_, v_params_1385_, v_name_1386_, v___x_1387_, v_numParams_1388_, v_val_1389_, v___x_1390_, v___x_1391_, v_ism2_1392_, v_x_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
lean_dec_ref(v_x_1393_);
return v_res_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4(lean_object* v_head_1400_, lean_object* v_ctors_1401_, lean_object* v_indName_1402_, lean_object* v_tail_1403_, lean_object* v_params_1404_, lean_object* v_name_1405_, lean_object* v___x_1406_, lean_object* v_numParams_1407_, lean_object* v_val_1408_, lean_object* v___x_1409_, lean_object* v___x_1410_, lean_object* v_t_1411_, lean_object* v___x_1412_, lean_object* v_ism1_1413_, lean_object* v_x_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
lean_object* v___f_1420_; uint8_t v___x_1421_; lean_object* v___x_1422_; 
v___f_1420_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__3___boxed), 19, 12);
lean_closure_set(v___f_1420_, 0, v_ism1_1413_);
lean_closure_set(v___f_1420_, 1, v_head_1400_);
lean_closure_set(v___f_1420_, 2, v_ctors_1401_);
lean_closure_set(v___f_1420_, 3, v_indName_1402_);
lean_closure_set(v___f_1420_, 4, v_tail_1403_);
lean_closure_set(v___f_1420_, 5, v_params_1404_);
lean_closure_set(v___f_1420_, 6, v_name_1405_);
lean_closure_set(v___f_1420_, 7, v___x_1406_);
lean_closure_set(v___f_1420_, 8, v_numParams_1407_);
lean_closure_set(v___f_1420_, 9, v_val_1408_);
lean_closure_set(v___f_1420_, 10, v___x_1409_);
lean_closure_set(v___f_1420_, 11, v___x_1410_);
v___x_1421_ = 0;
v___x_1422_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1411_, v___x_1412_, v___f_1420_, v___x_1421_, v___x_1421_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
return v___x_1422_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4___boxed(lean_object** _args){
lean_object* v_head_1423_ = _args[0];
lean_object* v_ctors_1424_ = _args[1];
lean_object* v_indName_1425_ = _args[2];
lean_object* v_tail_1426_ = _args[3];
lean_object* v_params_1427_ = _args[4];
lean_object* v_name_1428_ = _args[5];
lean_object* v___x_1429_ = _args[6];
lean_object* v_numParams_1430_ = _args[7];
lean_object* v_val_1431_ = _args[8];
lean_object* v___x_1432_ = _args[9];
lean_object* v___x_1433_ = _args[10];
lean_object* v_t_1434_ = _args[11];
lean_object* v___x_1435_ = _args[12];
lean_object* v_ism1_1436_ = _args[13];
lean_object* v_x_1437_ = _args[14];
lean_object* v___y_1438_ = _args[15];
lean_object* v___y_1439_ = _args[16];
lean_object* v___y_1440_ = _args[17];
lean_object* v___y_1441_ = _args[18];
lean_object* v___y_1442_ = _args[19];
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Lean_mkCasesOnSameCtorHet___lam__4(v_head_1423_, v_ctors_1424_, v_indName_1425_, v_tail_1426_, v_params_1427_, v_name_1428_, v___x_1429_, v_numParams_1430_, v_val_1431_, v___x_1432_, v___x_1433_, v_t_1434_, v___x_1435_, v_ism1_1436_, v_x_1437_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_);
lean_dec(v___y_1441_);
lean_dec_ref(v___y_1440_);
lean_dec(v___y_1439_);
lean_dec_ref(v___y_1438_);
lean_dec_ref(v_x_1437_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5(lean_object* v_numIndices_1444_, lean_object* v___x_1445_, lean_object* v_head_1446_, lean_object* v_ctors_1447_, lean_object* v_indName_1448_, lean_object* v_tail_1449_, lean_object* v_params_1450_, lean_object* v_name_1451_, lean_object* v___x_1452_, lean_object* v_numParams_1453_, lean_object* v_val_1454_, lean_object* v___x_1455_, lean_object* v_x_1456_, lean_object* v_t_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___f_1465_; uint8_t v___x_1466_; lean_object* v___x_1467_; 
v___x_1463_ = lean_nat_add(v_numIndices_1444_, v___x_1445_);
v___x_1464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1463_);
lean_inc_ref(v___x_1464_);
lean_inc_ref(v_t_1457_);
v___f_1465_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__4___boxed), 20, 13);
lean_closure_set(v___f_1465_, 0, v_head_1446_);
lean_closure_set(v___f_1465_, 1, v_ctors_1447_);
lean_closure_set(v___f_1465_, 2, v_indName_1448_);
lean_closure_set(v___f_1465_, 3, v_tail_1449_);
lean_closure_set(v___f_1465_, 4, v_params_1450_);
lean_closure_set(v___f_1465_, 5, v_name_1451_);
lean_closure_set(v___f_1465_, 6, v___x_1452_);
lean_closure_set(v___f_1465_, 7, v_numParams_1453_);
lean_closure_set(v___f_1465_, 8, v_val_1454_);
lean_closure_set(v___f_1465_, 9, v___x_1455_);
lean_closure_set(v___f_1465_, 10, v___x_1445_);
lean_closure_set(v___f_1465_, 11, v_t_1457_);
lean_closure_set(v___f_1465_, 12, v___x_1464_);
v___x_1466_ = 0;
v___x_1467_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1457_, v___x_1464_, v___f_1465_, v___x_1466_, v___x_1466_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5___boxed(lean_object** _args){
lean_object* v_numIndices_1468_ = _args[0];
lean_object* v___x_1469_ = _args[1];
lean_object* v_head_1470_ = _args[2];
lean_object* v_ctors_1471_ = _args[3];
lean_object* v_indName_1472_ = _args[4];
lean_object* v_tail_1473_ = _args[5];
lean_object* v_params_1474_ = _args[6];
lean_object* v_name_1475_ = _args[7];
lean_object* v___x_1476_ = _args[8];
lean_object* v_numParams_1477_ = _args[9];
lean_object* v_val_1478_ = _args[10];
lean_object* v___x_1479_ = _args[11];
lean_object* v_x_1480_ = _args[12];
lean_object* v_t_1481_ = _args[13];
lean_object* v___y_1482_ = _args[14];
lean_object* v___y_1483_ = _args[15];
lean_object* v___y_1484_ = _args[16];
lean_object* v___y_1485_ = _args[17];
lean_object* v___y_1486_ = _args[18];
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_Lean_mkCasesOnSameCtorHet___lam__5(v_numIndices_1468_, v___x_1469_, v_head_1470_, v_ctors_1471_, v_indName_1472_, v_tail_1473_, v_params_1474_, v_name_1475_, v___x_1476_, v_numParams_1477_, v_val_1478_, v___x_1479_, v_x_1480_, v_t_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_);
lean_dec(v___y_1485_);
lean_dec_ref(v___y_1484_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
lean_dec_ref(v_x_1480_);
lean_dec(v_numIndices_1468_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6(lean_object* v_numIndices_1490_, lean_object* v_head_1491_, lean_object* v_ctors_1492_, lean_object* v_indName_1493_, lean_object* v_tail_1494_, lean_object* v_name_1495_, lean_object* v___x_1496_, lean_object* v_numParams_1497_, lean_object* v_val_1498_, lean_object* v___x_1499_, lean_object* v_params_1500_, lean_object* v_t_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
lean_object* v___x_1507_; lean_object* v___f_1508_; lean_object* v___x_1509_; uint8_t v___x_1510_; lean_object* v___x_1511_; 
v___x_1507_ = lean_unsigned_to_nat(1u);
v___f_1508_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__5___boxed), 19, 12);
lean_closure_set(v___f_1508_, 0, v_numIndices_1490_);
lean_closure_set(v___f_1508_, 1, v___x_1507_);
lean_closure_set(v___f_1508_, 2, v_head_1491_);
lean_closure_set(v___f_1508_, 3, v_ctors_1492_);
lean_closure_set(v___f_1508_, 4, v_indName_1493_);
lean_closure_set(v___f_1508_, 5, v_tail_1494_);
lean_closure_set(v___f_1508_, 6, v_params_1500_);
lean_closure_set(v___f_1508_, 7, v_name_1495_);
lean_closure_set(v___f_1508_, 8, v___x_1496_);
lean_closure_set(v___f_1508_, 9, v_numParams_1497_);
lean_closure_set(v___f_1508_, 10, v_val_1498_);
lean_closure_set(v___f_1508_, 11, v___x_1499_);
v___x_1509_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0));
v___x_1510_ = 0;
v___x_1511_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1501_, v___x_1509_, v___f_1508_, v___x_1510_, v___x_1510_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_);
return v___x_1511_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6___boxed(lean_object** _args){
lean_object* v_numIndices_1512_ = _args[0];
lean_object* v_head_1513_ = _args[1];
lean_object* v_ctors_1514_ = _args[2];
lean_object* v_indName_1515_ = _args[3];
lean_object* v_tail_1516_ = _args[4];
lean_object* v_name_1517_ = _args[5];
lean_object* v___x_1518_ = _args[6];
lean_object* v_numParams_1519_ = _args[7];
lean_object* v_val_1520_ = _args[8];
lean_object* v___x_1521_ = _args[9];
lean_object* v_params_1522_ = _args[10];
lean_object* v_t_1523_ = _args[11];
lean_object* v___y_1524_ = _args[12];
lean_object* v___y_1525_ = _args[13];
lean_object* v___y_1526_ = _args[14];
lean_object* v___y_1527_ = _args[15];
lean_object* v___y_1528_ = _args[16];
_start:
{
lean_object* v_res_1529_; 
v_res_1529_ = l_Lean_mkCasesOnSameCtorHet___lam__6(v_numIndices_1512_, v_head_1513_, v_ctors_1514_, v_indName_1515_, v_tail_1516_, v_name_1517_, v___x_1518_, v_numParams_1519_, v_val_1520_, v___x_1521_, v_params_1522_, v_t_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
return v_res_1529_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7(lean_object* v_a_1530_, lean_object* v_declName_1531_, lean_object* v_levelParams_1532_, uint8_t v___x_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v___x_1539_; 
lean_inc_ref(v_a_1530_);
v___x_1539_ = lean_infer_type(v_a_1530_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_);
if (lean_ptr_tag(v___x_1539_) == 0)
{
lean_object* v_a_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v_a_1543_; lean_object* v___x_1545_; uint8_t v_isShared_1546_; uint8_t v_isSharedCheck_1551_; 
v_a_1540_ = lean_ctor_get(v___x_1539_, 0);
lean_inc(v_a_1540_);
lean_dec_ref_known(v___x_1539_, 1);
v___x_1541_ = lean_box(1);
v___x_1542_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_declName_1531_, v_levelParams_1532_, v_a_1540_, v_a_1530_, v___x_1541_, v___y_1537_);
v_a_1543_ = lean_ctor_get(v___x_1542_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1542_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1545_ = v___x_1542_;
v_isShared_1546_ = v_isSharedCheck_1551_;
goto v_resetjp_1544_;
}
else
{
lean_inc(v_a_1543_);
lean_dec(v___x_1542_);
v___x_1545_ = lean_box(0);
v_isShared_1546_ = v_isSharedCheck_1551_;
goto v_resetjp_1544_;
}
v_resetjp_1544_:
{
lean_object* v___x_1548_; 
if (v_isShared_1546_ == 0)
{
lean_ctor_set_tag(v___x_1545_, 1);
v___x_1548_ = v___x_1545_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_a_1543_);
v___x_1548_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
lean_object* v___x_1549_; 
v___x_1549_ = l_Lean_addDecl(v___x_1548_, v___x_1533_, v___y_1536_, v___y_1537_);
return v___x_1549_;
}
}
}
else
{
lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1559_; 
lean_dec(v_levelParams_1532_);
lean_dec(v_declName_1531_);
lean_dec_ref(v_a_1530_);
v_a_1552_ = lean_ctor_get(v___x_1539_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1539_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1554_ = v___x_1539_;
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_dec(v___x_1539_);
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
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7___boxed(lean_object* v_a_1560_, lean_object* v_declName_1561_, lean_object* v_levelParams_1562_, lean_object* v___x_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_){
_start:
{
uint8_t v___x_21871__boxed_1569_; lean_object* v_res_1570_; 
v___x_21871__boxed_1569_ = lean_unbox(v___x_1563_);
v_res_1570_ = l_Lean_mkCasesOnSameCtorHet___lam__7(v_a_1560_, v_declName_1561_, v_levelParams_1562_, v___x_21871__boxed_1569_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_);
lean_dec(v___y_1567_);
lean_dec_ref(v___y_1566_);
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
return v_res_1570_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(lean_object* v_a_1571_, lean_object* v_a_1572_){
_start:
{
if (!lean_is_scalar(v_a_1571_))
{
lean_object* v_head_1574_; lean_object* v_tail_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1584_; 
v_head_1574_ = lean_ctor_get(v_a_1571_, 0);
v_tail_1575_ = lean_ctor_get(v_a_1571_, 1);
v_isSharedCheck_1584_ = !lean_is_exclusive(v_a_1571_);
if (v_isSharedCheck_1584_ == 0)
{
v___x_1577_ = v_a_1571_;
v_isShared_1578_ = v_isSharedCheck_1584_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_tail_1575_);
lean_inc(v_head_1574_);
lean_dec(v_a_1571_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1584_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v___x_1579_; lean_object* v___x_1581_; 
v___x_1579_ = l_Lean_mkLevelParam(v_head_1574_);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 1, v_a_1572_);
lean_ctor_set(v___x_1577_, 0, v___x_1579_);
v___x_1581_ = v___x_1577_;
goto v_reusejp_1580_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1579_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v_a_1572_);
v___x_1581_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1580_;
}
v_reusejp_1580_:
{
v_a_1571_ = v_tail_1575_;
v_a_1572_ = v___x_1581_;
goto _start;
}
}
}
else
{
lean_object* v___x_1573_; 
v___x_1573_ = l_List_reverse___redArg(v_a_1572_);
return v___x_1573_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(lean_object* v_msgData_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v___x_1591_; lean_object* v_env_1592_; uint8_t v___x_1593_; lean_object* v_env_1594_; lean_object* v___x_1595_; lean_object* v_toCold_1596_; lean_object* v_mctx_1597_; lean_object* v_lctx_1598_; lean_object* v_options_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1591_ = lean_st_ref_get(v___y_1589_);
v_env_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc_ref(v_env_1592_);
lean_dec(v___x_1591_);
v___x_1593_ = 0;
v_env_1594_ = l_Lean_Environment_setRecordingDeps(v_env_1592_, v___x_1593_);
v___x_1595_ = lean_st_ref_get(v___y_1587_);
v_toCold_1596_ = lean_ctor_get(v___y_1588_, 0);
v_mctx_1597_ = lean_ctor_get(v___x_1595_, 0);
lean_inc_ref(v_mctx_1597_);
lean_dec(v___x_1595_);
v_lctx_1598_ = lean_ctor_get(v___y_1586_, 2);
v_options_1599_ = lean_ctor_get(v_toCold_1596_, 2);
lean_inc_ref(v_options_1599_);
lean_inc_ref(v_lctx_1598_);
v___x_1600_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1600_, 0, v_env_1594_);
lean_ctor_set(v___x_1600_, 1, v_mctx_1597_);
lean_ctor_set(v___x_1600_, 2, v_lctx_1598_);
lean_ctor_set(v___x_1600_, 3, v_options_1599_);
v___x_1601_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1601_, 0, v___x_1600_);
lean_ctor_set(v___x_1601_, 1, v_msgData_1585_);
v___x_1602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
return v___x_1602_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27___boxed(lean_object* v_msgData_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(v_msgData_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
return v_res_1609_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(lean_object* v_msg_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_){
_start:
{
lean_object* v_ref_1616_; lean_object* v___x_1617_; lean_object* v_a_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1626_; 
v_ref_1616_ = lean_ctor_get(v___y_1613_, 2);
v___x_1617_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(v_msg_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_);
v_a_1618_ = lean_ctor_get(v___x_1617_, 0);
v_isSharedCheck_1626_ = !lean_is_exclusive(v___x_1617_);
if (v_isSharedCheck_1626_ == 0)
{
v___x_1620_ = v___x_1617_;
v_isShared_1621_ = v_isSharedCheck_1626_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_a_1618_);
lean_dec(v___x_1617_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1626_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1622_; lean_object* v___x_1624_; 
lean_inc(v_ref_1616_);
v___x_1622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1622_, 0, v_ref_1616_);
lean_ctor_set(v___x_1622_, 1, v_a_1618_);
if (v_isShared_1621_ == 0)
{
lean_ctor_set_tag(v___x_1620_, 1);
lean_ctor_set(v___x_1620_, 0, v___x_1622_);
v___x_1624_ = v___x_1620_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v___x_1622_);
v___x_1624_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
return v___x_1624_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg___boxed(lean_object* v_msg_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_1627_, v___y_1628_, v___y_1629_, v___y_1630_, v___y_1631_);
lean_dec(v___y_1631_);
lean_dec_ref(v___y_1630_);
lean_dec(v___y_1629_);
lean_dec_ref(v___y_1628_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(lean_object* v_ref_1634_, lean_object* v_msg_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
lean_object* v_toCold_1641_; lean_object* v_currRecDepth_1642_; lean_object* v_ref_1643_; uint16_t v_optionFlags_1644_; uint8_t v_suppressElabErrors_1645_; uint8_t v_checkDeprecated_1646_; uint8_t v_isRecordingDeps_1647_; lean_object* v_ref_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v_toCold_1641_ = lean_ctor_get(v___y_1638_, 0);
v_currRecDepth_1642_ = lean_ctor_get(v___y_1638_, 1);
v_ref_1643_ = lean_ctor_get(v___y_1638_, 2);
v_optionFlags_1644_ = lean_ctor_get_uint16(v___y_1638_, sizeof(void*)*3);
v_suppressElabErrors_1645_ = lean_ctor_get_uint8(v___y_1638_, sizeof(void*)*3 + 2);
v_checkDeprecated_1646_ = lean_ctor_get_uint8(v___y_1638_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1647_ = lean_ctor_get_uint8(v___y_1638_, sizeof(void*)*3 + 4);
v_ref_1648_ = l_Lean_replaceRef(v_ref_1634_, v_ref_1643_);
lean_inc(v_currRecDepth_1642_);
lean_inc_ref(v_toCold_1641_);
v___x_1649_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1649_, 0, v_toCold_1641_);
lean_ctor_set(v___x_1649_, 1, v_currRecDepth_1642_);
lean_ctor_set(v___x_1649_, 2, v_ref_1648_);
lean_ctor_set_uint16(v___x_1649_, sizeof(void*)*3, v_optionFlags_1644_);
lean_ctor_set_uint8(v___x_1649_, sizeof(void*)*3 + 2, v_suppressElabErrors_1645_);
lean_ctor_set_uint8(v___x_1649_, sizeof(void*)*3 + 3, v_checkDeprecated_1646_);
lean_ctor_set_uint8(v___x_1649_, sizeof(void*)*3 + 4, v_isRecordingDeps_1647_);
v___x_1650_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_1635_, v___y_1636_, v___y_1637_, v___x_1649_, v___y_1639_);
lean_dec_ref_known(v___x_1649_, 3);
return v___x_1650_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg___boxed(lean_object* v_ref_1651_, lean_object* v_msg_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
lean_object* v_res_1658_; 
v_res_1658_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_1651_, v_msg_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
lean_dec(v_ref_1651_);
return v_res_1658_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0(void){
_start:
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1659_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1660_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1659_);
return v___x_1660_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1(void){
_start:
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; 
v___x_1661_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0);
v___x_1662_ = lean_unsigned_to_nat(0u);
v___x_1663_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1662_);
lean_ctor_set(v___x_1663_, 1, v___x_1662_);
lean_ctor_set(v___x_1663_, 2, v___x_1662_);
lean_ctor_set(v___x_1663_, 3, v___x_1662_);
lean_ctor_set(v___x_1663_, 4, v___x_1661_);
lean_ctor_set(v___x_1663_, 5, v___x_1661_);
lean_ctor_set(v___x_1663_, 6, v___x_1661_);
lean_ctor_set(v___x_1663_, 7, v___x_1661_);
lean_ctor_set(v___x_1663_, 8, v___x_1661_);
lean_ctor_set(v___x_1663_, 9, v___x_1661_);
lean_ctor_set(v___x_1663_, 10, v___x_1661_);
return v___x_1663_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2(void){
_start:
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1664_ = lean_unsigned_to_nat(32u);
v___x_1665_ = lean_mk_empty_array_with_capacity(v___x_1664_);
v___x_1666_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1665_);
return v___x_1666_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3(void){
_start:
{
size_t v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
v___x_1667_ = ((size_t)5ULL);
v___x_1668_ = lean_unsigned_to_nat(0u);
v___x_1669_ = lean_unsigned_to_nat(32u);
v___x_1670_ = lean_mk_empty_array_with_capacity(v___x_1669_);
v___x_1671_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2);
v___x_1672_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1672_, 0, v___x_1671_);
lean_ctor_set(v___x_1672_, 1, v___x_1670_);
lean_ctor_set(v___x_1672_, 2, v___x_1668_);
lean_ctor_set(v___x_1672_, 3, v___x_1668_);
lean_ctor_set_usize(v___x_1672_, 4, v___x_1667_);
return v___x_1672_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4(void){
_start:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1673_ = lean_box(1);
v___x_1674_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3);
v___x_1675_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0);
v___x_1676_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1676_, 0, v___x_1675_);
lean_ctor_set(v___x_1676_, 1, v___x_1674_);
lean_ctor_set(v___x_1676_, 2, v___x_1673_);
return v___x_1676_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6(void){
_start:
{
lean_object* v___x_1678_; lean_object* v___x_1679_; 
v___x_1678_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__5));
v___x_1679_ = l_Lean_stringToMessageData(v___x_1678_);
return v___x_1679_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1681_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__7));
v___x_1682_ = l_Lean_stringToMessageData(v___x_1681_);
return v___x_1682_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10(void){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1684_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__9));
v___x_1685_ = l_Lean_stringToMessageData(v___x_1684_);
return v___x_1685_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12(void){
_start:
{
lean_object* v___x_1687_; lean_object* v___x_1688_; 
v___x_1687_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__11));
v___x_1688_ = l_Lean_stringToMessageData(v___x_1687_);
return v___x_1688_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14(void){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; 
v___x_1690_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__13));
v___x_1691_ = l_Lean_stringToMessageData(v___x_1690_);
return v___x_1691_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16(void){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__15));
v___x_1694_ = l_Lean_stringToMessageData(v___x_1693_);
return v___x_1694_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18(void){
_start:
{
lean_object* v___x_1696_; lean_object* v___x_1697_; 
v___x_1696_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__17));
v___x_1697_ = l_Lean_stringToMessageData(v___x_1696_);
return v___x_1697_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20(void){
_start:
{
lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1699_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__19));
v___x_1700_ = l_Lean_stringToMessageData(v___x_1699_);
return v___x_1700_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22(void){
_start:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1702_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__21));
v___x_1703_ = l_Lean_stringToMessageData(v___x_1702_);
return v___x_1703_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24(void){
_start:
{
lean_object* v___x_1705_; lean_object* v___x_1706_; 
v___x_1705_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__23));
v___x_1706_ = l_Lean_stringToMessageData(v___x_1705_);
return v___x_1706_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26(void){
_start:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1708_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__25));
v___x_1709_ = l_Lean_stringToMessageData(v___x_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(lean_object* v_msg_1710_, lean_object* v_declHint_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v_env_1716_; uint8_t v___x_1717_; 
v___x_1714_ = lean_box(0);
v___x_1715_ = lean_st_ref_get(v___y_1712_);
v_env_1716_ = lean_ctor_get(v___x_1715_, 0);
lean_inc_ref(v_env_1716_);
lean_dec(v___x_1715_);
v___x_1717_ = l_Lean_Name_isAnonymous(v_declHint_1711_);
if (v___x_1717_ == 0)
{
uint8_t v_isExporting_1718_; 
v_isExporting_1718_ = lean_ctor_get_uint8(v_env_1716_, sizeof(void*)*13);
if (v_isExporting_1718_ == 0)
{
lean_object* v___x_1719_; 
lean_dec_ref(v_env_1716_);
lean_dec(v_declHint_1711_);
v___x_1719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1719_, 0, v_msg_1710_);
return v___x_1719_;
}
else
{
lean_object* v___x_1720_; uint8_t v___x_1721_; 
lean_inc_ref(v_env_1716_);
v___x_1720_ = l_Lean_Environment_setExporting(v_env_1716_, v___x_1717_);
v___x_1721_ = l_Lean_Environment_contains(v___x_1720_, v_declHint_1711_, v_isExporting_1718_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; 
lean_dec_ref(v___x_1720_);
lean_dec_ref(v_env_1716_);
lean_dec(v_declHint_1711_);
v___x_1722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1722_, 0, v_msg_1710_);
return v___x_1722_;
}
else
{
lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v_c_1728_; lean_object* v___x_1729_; 
v___x_1723_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1);
v___x_1724_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4);
v___x_1725_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1720_);
v___x_1726_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1720_);
lean_ctor_set(v___x_1726_, 1, v___x_1723_);
lean_ctor_set(v___x_1726_, 2, v___x_1724_);
lean_ctor_set(v___x_1726_, 3, v___x_1725_);
lean_inc(v_declHint_1711_);
v___x_1727_ = l_Lean_MessageData_ofConstName(v_declHint_1711_, v___x_1717_);
v_c_1728_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1728_, 0, v___x_1726_);
lean_ctor_set(v_c_1728_, 1, v___x_1727_);
v___x_1729_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1720_, v_declHint_1711_);
lean_dec_ref(v___x_1720_);
if (!lean_is_scalar(v___x_1729_))
{
lean_object* v_val_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1790_; 
v_val_1737_ = lean_ctor_get(v___x_1729_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1729_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1739_ = v___x_1729_;
v_isShared_1740_ = v_isSharedCheck_1790_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_val_1737_);
lean_dec(v___x_1729_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1790_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v___x_1741_; lean_object* v_modules_1742_; lean_object* v_moduleNames_1743_; lean_object* v_mod_1744_; uint8_t v___x_1759_; 
v___x_1741_ = l_Lean_Environment_header(v_env_1716_);
lean_dec_ref(v_env_1716_);
v_modules_1742_ = lean_ctor_get(v___x_1741_, 3);
lean_inc_ref(v_modules_1742_);
v_moduleNames_1743_ = lean_ctor_get(v___x_1741_, 4);
lean_inc_ref(v_moduleNames_1743_);
lean_dec_ref(v___x_1741_);
v_mod_1744_ = lean_array_get(v___x_1714_, v_moduleNames_1743_, v_val_1737_);
lean_dec_ref(v_moduleNames_1743_);
v___x_1759_ = l_Lean_isPrivateName(v_declHint_1711_);
lean_dec(v_declHint_1711_);
if (v___x_1759_ == 0)
{
lean_object* v___x_1760_; uint8_t v___x_1761_; 
v___x_1760_ = lean_array_get_size(v_modules_1742_);
v___x_1761_ = lean_nat_dec_lt(v_val_1737_, v___x_1760_);
if (v___x_1761_ == 0)
{
lean_dec_ref(v_modules_1742_);
lean_dec(v_val_1737_);
goto v___jp_1745_;
}
else
{
lean_object* v___x_1762_; lean_object* v_toImport_1763_; uint8_t v_isExported_1764_; 
v___x_1762_ = lean_array_fget(v_modules_1742_, v_val_1737_);
lean_dec(v_val_1737_);
lean_dec_ref(v_modules_1742_);
v_toImport_1763_ = lean_ctor_get(v___x_1762_, 0);
lean_inc_ref(v_toImport_1763_);
lean_dec(v___x_1762_);
v_isExported_1764_ = lean_ctor_get_uint8(v_toImport_1763_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1763_);
if (v_isExported_1764_ == 0)
{
goto v___jp_1745_;
}
else
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_del_object(v___x_1739_);
v___x_1765_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16);
v___x_1766_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1765_);
lean_ctor_set(v___x_1766_, 1, v_c_1728_);
v___x_1767_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18);
v___x_1768_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1766_);
lean_ctor_set(v___x_1768_, 1, v___x_1767_);
v___x_1769_ = l_Lean_MessageData_ofName(v_mod_1744_);
lean_inc_ref(v___x_1769_);
v___x_1770_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1768_);
lean_ctor_set(v___x_1770_, 1, v___x_1769_);
v___x_1771_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20);
v___x_1772_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1770_);
lean_ctor_set(v___x_1772_, 1, v___x_1771_);
v___x_1773_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1772_);
lean_ctor_set(v___x_1773_, 1, v___x_1769_);
v___x_1774_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22);
v___x_1775_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1773_);
lean_ctor_set(v___x_1775_, 1, v___x_1774_);
v___x_1776_ = l_Lean_MessageData_note(v___x_1775_);
v___x_1777_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1777_, 0, v_msg_1710_);
lean_ctor_set(v___x_1777_, 1, v___x_1776_);
v___x_1778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
return v___x_1778_;
}
}
}
else
{
lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; 
lean_dec_ref(v_modules_1742_);
lean_del_object(v___x_1739_);
lean_dec(v_val_1737_);
v___x_1779_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6);
v___x_1780_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1779_);
lean_ctor_set(v___x_1780_, 1, v_c_1728_);
v___x_1781_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24);
v___x_1782_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1780_);
lean_ctor_set(v___x_1782_, 1, v___x_1781_);
v___x_1783_ = l_Lean_MessageData_ofName(v_mod_1744_);
v___x_1784_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1782_);
lean_ctor_set(v___x_1784_, 1, v___x_1783_);
v___x_1785_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26);
v___x_1786_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1784_);
lean_ctor_set(v___x_1786_, 1, v___x_1785_);
v___x_1787_ = l_Lean_MessageData_note(v___x_1786_);
v___x_1788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1788_, 0, v_msg_1710_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
v___x_1789_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
return v___x_1789_;
}
v___jp_1745_:
{
lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1757_; 
v___x_1746_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10);
v___x_1747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1746_);
lean_ctor_set(v___x_1747_, 1, v_c_1728_);
v___x_1748_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12);
v___x_1749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1747_);
lean_ctor_set(v___x_1749_, 1, v___x_1748_);
v___x_1750_ = l_Lean_MessageData_ofName(v_mod_1744_);
v___x_1751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1749_);
lean_ctor_set(v___x_1751_, 1, v___x_1750_);
v___x_1752_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14);
v___x_1753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1753_, 0, v___x_1751_);
lean_ctor_set(v___x_1753_, 1, v___x_1752_);
v___x_1754_ = l_Lean_MessageData_note(v___x_1753_);
v___x_1755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1755_, 0, v_msg_1710_);
lean_ctor_set(v___x_1755_, 1, v___x_1754_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set_tag(v___x_1739_, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1755_);
v___x_1757_ = v___x_1739_;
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
}
else
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
lean_dec_ref(v_env_1716_);
lean_dec(v_declHint_1711_);
v___x_1730_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6);
v___x_1731_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1730_);
lean_ctor_set(v___x_1731_, 1, v_c_1728_);
v___x_1732_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8);
v___x_1733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1731_);
lean_ctor_set(v___x_1733_, 1, v___x_1732_);
v___x_1734_ = l_Lean_MessageData_note(v___x_1733_);
v___x_1735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1735_, 0, v_msg_1710_);
lean_ctor_set(v___x_1735_, 1, v___x_1734_);
v___x_1736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1735_);
return v___x_1736_;
}
}
}
}
else
{
lean_object* v___x_1791_; 
lean_dec_ref(v_env_1716_);
lean_dec(v_declHint_1711_);
v___x_1791_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1791_, 0, v_msg_1710_);
return v___x_1791_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___boxed(lean_object* v_msg_1792_, lean_object* v_declHint_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_){
_start:
{
lean_object* v_res_1796_; 
v_res_1796_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_1792_, v_declHint_1793_, v___y_1794_);
lean_dec(v___y_1794_);
return v_res_1796_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(lean_object* v_msg_1797_, lean_object* v_declHint_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_){
_start:
{
lean_object* v___x_1804_; lean_object* v_a_1805_; lean_object* v___x_1807_; uint8_t v_isShared_1808_; uint8_t v_isSharedCheck_1814_; 
v___x_1804_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_1797_, v_declHint_1798_, v___y_1802_);
v_a_1805_ = lean_ctor_get(v___x_1804_, 0);
v_isSharedCheck_1814_ = !lean_is_exclusive(v___x_1804_);
if (v_isSharedCheck_1814_ == 0)
{
v___x_1807_ = v___x_1804_;
v_isShared_1808_ = v_isSharedCheck_1814_;
goto v_resetjp_1806_;
}
else
{
lean_inc(v_a_1805_);
lean_dec(v___x_1804_);
v___x_1807_ = lean_box(0);
v_isShared_1808_ = v_isSharedCheck_1814_;
goto v_resetjp_1806_;
}
v_resetjp_1806_:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1812_; 
v___x_1809_ = l_Lean_unknownIdentifierMessageTag;
v___x_1810_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1810_, 0, v___x_1809_);
lean_ctor_set(v___x_1810_, 1, v_a_1805_);
if (v_isShared_1808_ == 0)
{
lean_ctor_set(v___x_1807_, 0, v___x_1810_);
v___x_1812_ = v___x_1807_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___x_1810_);
v___x_1812_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
return v___x_1812_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25___boxed(lean_object* v_msg_1815_, lean_object* v_declHint_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(v_msg_1815_, v_declHint_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_);
lean_dec(v___y_1820_);
lean_dec_ref(v___y_1819_);
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(lean_object* v_ref_1823_, lean_object* v_msg_1824_, lean_object* v_declHint_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_){
_start:
{
lean_object* v___x_1831_; lean_object* v_a_1832_; lean_object* v___x_1833_; 
v___x_1831_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(v_msg_1824_, v_declHint_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_);
v_a_1832_ = lean_ctor_get(v___x_1831_, 0);
lean_inc(v_a_1832_);
lean_dec_ref(v___x_1831_);
v___x_1833_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_1823_, v_a_1832_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg___boxed(lean_object* v_ref_1834_, lean_object* v_msg_1835_, lean_object* v_declHint_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_){
_start:
{
lean_object* v_res_1842_; 
v_res_1842_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_1834_, v_msg_1835_, v_declHint_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
lean_dec(v___y_1840_);
lean_dec_ref(v___y_1839_);
lean_dec(v___y_1838_);
lean_dec_ref(v___y_1837_);
lean_dec(v_ref_1834_);
return v_res_1842_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1844_; lean_object* v___x_1845_; 
v___x_1844_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0));
v___x_1845_ = l_Lean_stringToMessageData(v___x_1844_);
return v___x_1845_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1847_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2));
v___x_1848_ = l_Lean_stringToMessageData(v___x_1847_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(lean_object* v_ref_1849_, lean_object* v_constName_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_){
_start:
{
lean_object* v___x_1856_; uint8_t v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1856_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1);
v___x_1857_ = 0;
lean_inc(v_constName_1850_);
v___x_1858_ = l_Lean_MessageData_ofConstName(v_constName_1850_, v___x_1857_);
v___x_1859_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1856_);
lean_ctor_set(v___x_1859_, 1, v___x_1858_);
v___x_1860_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3);
v___x_1861_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1859_);
lean_ctor_set(v___x_1861_, 1, v___x_1860_);
v___x_1862_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_1849_, v___x_1861_, v_constName_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___boxed(lean_object* v_ref_1863_, lean_object* v_constName_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_){
_start:
{
lean_object* v_res_1870_; 
v_res_1870_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_1863_, v_constName_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
lean_dec(v___y_1868_);
lean_dec_ref(v___y_1867_);
lean_dec(v___y_1866_);
lean_dec_ref(v___y_1865_);
lean_dec(v_ref_1863_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(lean_object* v_constName_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_){
_start:
{
lean_object* v_ref_1877_; lean_object* v___x_1878_; 
v_ref_1877_ = lean_ctor_get(v___y_1874_, 2);
v___x_1878_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_1877_, v_constName_1871_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_){
_start:
{
lean_object* v_res_1885_; 
v_res_1885_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_);
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(lean_object* v_constName_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_){
_start:
{
lean_object* v___x_1892_; lean_object* v_env_1893_; uint8_t v___x_1894_; lean_object* v___x_1895_; 
v___x_1892_ = lean_st_ref_get(v___y_1890_);
v_env_1893_ = lean_ctor_get(v___x_1892_, 0);
lean_inc_ref(v_env_1893_);
lean_dec(v___x_1892_);
v___x_1894_ = 0;
v___x_1895_ = l_Lean_Environment_findConstVal_x3f(v_env_1893_, v_constName_1886_, v___x_1894_);
lean_dec_ref(v_env_1893_);
if (!lean_is_scalar(v___x_1895_))
{
lean_object* v_val_1897_; lean_object* v___x_1899_; uint8_t v_isShared_1900_; uint8_t v_isSharedCheck_1904_; 
lean_dec(v_constName_1886_);
v_val_1897_ = lean_ctor_get(v___x_1895_, 0);
v_isSharedCheck_1904_ = !lean_is_exclusive(v___x_1895_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1899_ = v___x_1895_;
v_isShared_1900_ = v_isSharedCheck_1904_;
goto v_resetjp_1898_;
}
else
{
lean_inc(v_val_1897_);
lean_dec(v___x_1895_);
v___x_1899_ = lean_box(0);
v_isShared_1900_ = v_isSharedCheck_1904_;
goto v_resetjp_1898_;
}
v_resetjp_1898_:
{
lean_object* v___x_1902_; 
if (v_isShared_1900_ == 0)
{
lean_ctor_set_tag(v___x_1899_, 0);
v___x_1902_ = v___x_1899_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v_val_1897_);
v___x_1902_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
return v___x_1902_;
}
}
}
else
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
return v___x_1896_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1___boxed(lean_object* v_constName_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_){
_start:
{
lean_object* v_res_1911_; 
v_res_1911_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v_constName_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_);
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
return v_res_1911_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0(void){
_start:
{
lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1912_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1913_, 0, v___x_1912_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg(){
_start:
{
lean_object* v___x_1915_; 
v___x_1915_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___boxed(lean_object* v___dummy_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg();
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(lean_object* v___y_1918_, uint8_t v_isExporting_1919_, lean_object* v___x_1920_, lean_object* v___y_1921_, lean_object* v___x_1922_, lean_object* v_a_x3f_1923_){
_start:
{
lean_object* v___x_1925_; lean_object* v_env_1926_; lean_object* v_nextMacroScope_1927_; lean_object* v_ngen_1928_; lean_object* v_auxDeclNGen_1929_; lean_object* v_traceState_1930_; lean_object* v_recordedDeps_1931_; lean_object* v_messages_1932_; lean_object* v_infoState_1933_; lean_object* v_snapshotTasks_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1959_; 
v___x_1925_ = lean_st_ref_take(v___y_1918_);
v_env_1926_ = lean_ctor_get(v___x_1925_, 0);
v_nextMacroScope_1927_ = lean_ctor_get(v___x_1925_, 1);
v_ngen_1928_ = lean_ctor_get(v___x_1925_, 2);
v_auxDeclNGen_1929_ = lean_ctor_get(v___x_1925_, 3);
v_traceState_1930_ = lean_ctor_get(v___x_1925_, 4);
v_recordedDeps_1931_ = lean_ctor_get(v___x_1925_, 6);
v_messages_1932_ = lean_ctor_get(v___x_1925_, 7);
v_infoState_1933_ = lean_ctor_get(v___x_1925_, 8);
v_snapshotTasks_1934_ = lean_ctor_get(v___x_1925_, 9);
v_isSharedCheck_1959_ = !lean_is_exclusive(v___x_1925_);
if (v_isSharedCheck_1959_ == 0)
{
lean_object* v_unused_1960_; 
v_unused_1960_ = lean_ctor_get(v___x_1925_, 5);
lean_dec(v_unused_1960_);
v___x_1936_ = v___x_1925_;
v_isShared_1937_ = v_isSharedCheck_1959_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_snapshotTasks_1934_);
lean_inc(v_infoState_1933_);
lean_inc(v_messages_1932_);
lean_inc(v_recordedDeps_1931_);
lean_inc(v_traceState_1930_);
lean_inc(v_auxDeclNGen_1929_);
lean_inc(v_ngen_1928_);
lean_inc(v_nextMacroScope_1927_);
lean_inc(v_env_1926_);
lean_dec(v___x_1925_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1959_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___x_1938_; lean_object* v___x_1940_; 
v___x_1938_ = l_Lean_Environment_setExporting(v_env_1926_, v_isExporting_1919_);
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 5, v___x_1920_);
lean_ctor_set(v___x_1936_, 0, v___x_1938_);
v___x_1940_ = v___x_1936_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1958_; 
v_reuseFailAlloc_1958_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1958_, 0, v___x_1938_);
lean_ctor_set(v_reuseFailAlloc_1958_, 1, v_nextMacroScope_1927_);
lean_ctor_set(v_reuseFailAlloc_1958_, 2, v_ngen_1928_);
lean_ctor_set(v_reuseFailAlloc_1958_, 3, v_auxDeclNGen_1929_);
lean_ctor_set(v_reuseFailAlloc_1958_, 4, v_traceState_1930_);
lean_ctor_set(v_reuseFailAlloc_1958_, 5, v___x_1920_);
lean_ctor_set(v_reuseFailAlloc_1958_, 6, v_recordedDeps_1931_);
lean_ctor_set(v_reuseFailAlloc_1958_, 7, v_messages_1932_);
lean_ctor_set(v_reuseFailAlloc_1958_, 8, v_infoState_1933_);
lean_ctor_set(v_reuseFailAlloc_1958_, 9, v_snapshotTasks_1934_);
v___x_1940_ = v_reuseFailAlloc_1958_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v_mctx_1943_; lean_object* v_zetaDeltaFVarIds_1944_; lean_object* v_postponed_1945_; lean_object* v_diag_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1956_; 
v___x_1941_ = lean_st_ref_put(v___y_1918_, v___x_1940_);
v___x_1942_ = lean_st_ref_take(v___y_1921_);
v_mctx_1943_ = lean_ctor_get(v___x_1942_, 0);
v_zetaDeltaFVarIds_1944_ = lean_ctor_get(v___x_1942_, 2);
v_postponed_1945_ = lean_ctor_get(v___x_1942_, 3);
v_diag_1946_ = lean_ctor_get(v___x_1942_, 4);
v_isSharedCheck_1956_ = !lean_is_exclusive(v___x_1942_);
if (v_isSharedCheck_1956_ == 0)
{
lean_object* v_unused_1957_; 
v_unused_1957_ = lean_ctor_get(v___x_1942_, 1);
lean_dec(v_unused_1957_);
v___x_1948_ = v___x_1942_;
v_isShared_1949_ = v_isSharedCheck_1956_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_diag_1946_);
lean_inc(v_postponed_1945_);
lean_inc(v_zetaDeltaFVarIds_1944_);
lean_inc(v_mctx_1943_);
lean_dec(v___x_1942_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1956_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1950_; lean_object* v___x_1952_; 
v___x_1950_ = lean_box(0);
if (v_isShared_1949_ == 0)
{
lean_ctor_set(v___x_1948_, 1, v___x_1922_);
v___x_1952_ = v___x_1948_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v_mctx_1943_);
lean_ctor_set(v_reuseFailAlloc_1955_, 1, v___x_1922_);
lean_ctor_set(v_reuseFailAlloc_1955_, 2, v_zetaDeltaFVarIds_1944_);
lean_ctor_set(v_reuseFailAlloc_1955_, 3, v_postponed_1945_);
lean_ctor_set(v_reuseFailAlloc_1955_, 4, v_diag_1946_);
v___x_1952_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; 
v___x_1953_ = lean_st_ref_put(v___y_1921_, v___x_1952_);
v___x_1954_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1950_);
return v___x_1954_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0___boxed(lean_object* v___y_1961_, lean_object* v_isExporting_1962_, lean_object* v___x_1963_, lean_object* v___y_1964_, lean_object* v___x_1965_, lean_object* v_a_x3f_1966_, lean_object* v___y_1967_){
_start:
{
uint8_t v_isExporting_boxed_1968_; lean_object* v_res_1969_; 
v_isExporting_boxed_1968_ = lean_unbox(v_isExporting_1962_);
v_res_1969_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1961_, v_isExporting_boxed_1968_, v___x_1963_, v___y_1964_, v___x_1965_, v_a_x3f_1966_);
lean_dec(v_a_x3f_1966_);
lean_dec(v___y_1964_);
lean_dec(v___y_1961_);
return v_res_1969_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1970_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1971_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1970_);
return v___x_1971_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1(void){
_start:
{
lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___x_1972_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
lean_ctor_set(v___x_1973_, 1, v___x_1972_);
return v___x_1973_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_1974_; 
v___x_1974_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg();
return v___x_1974_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3(void){
_start:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; 
v___x_1975_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1976_, 0, v___x_1975_);
lean_ctor_set(v___x_1976_, 1, v___x_1975_);
return v___x_1976_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; 
v___x_1977_ = lean_unsigned_to_nat(0u);
v___x_1978_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1979_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1978_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
lean_ctor_set(v___x_1979_, 2, v___x_1977_);
return v___x_1979_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5(void){
_start:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1980_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0);
v___x_1981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1980_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
return v___x_1981_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6(void){
_start:
{
lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1982_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0);
v___x_1983_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5);
v___x_1984_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4);
v___x_1985_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3);
v___x_1986_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1987_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
v___x_1988_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1987_);
lean_ctor_set(v___x_1988_, 1, v___x_1986_);
lean_ctor_set(v___x_1988_, 2, v___x_1985_);
lean_ctor_set(v___x_1988_, 3, v___x_1986_);
lean_ctor_set(v___x_1988_, 4, v___x_1986_);
lean_ctor_set(v___x_1988_, 5, v___x_1986_);
lean_ctor_set(v___x_1988_, 6, v___x_1984_);
lean_ctor_set(v___x_1988_, 7, v___x_1983_);
lean_ctor_set(v___x_1988_, 8, v___x_1982_);
return v___x_1988_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(lean_object* v_x_1989_, uint8_t v_isExporting_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_){
_start:
{
lean_object* v___x_1996_; lean_object* v_env_1997_; lean_object* v___x_1998_; uint8_t v_isModule_1999_; 
v___x_1996_ = lean_st_ref_get(v___y_1994_);
v_env_1997_ = lean_ctor_get(v___x_1996_, 0);
lean_inc_ref(v_env_1997_);
lean_dec(v___x_1996_);
v___x_1998_ = l_Lean_Environment_header(v_env_1997_);
v_isModule_1999_ = lean_ctor_get_uint8(v___x_1998_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1998_);
if (v_isModule_1999_ == 0)
{
lean_object* v___x_2000_; 
lean_dec_ref(v_env_1997_);
lean_inc(v___y_1994_);
lean_inc_ref(v___y_1993_);
lean_inc(v___y_1992_);
lean_inc_ref(v___y_1991_);
v___x_2000_ = lean_apply_5(v_x_1989_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, lean_box(0));
return v___x_2000_;
}
else
{
uint8_t v_isExporting_2001_; 
v_isExporting_2001_ = lean_ctor_get_uint8(v_env_1997_, sizeof(void*)*13);
lean_dec_ref(v_env_1997_);
if (v_isExporting_1990_ == 0)
{
if (v_isExporting_2001_ == 0)
{
lean_object* v___x_2068_; 
lean_inc(v___y_1994_);
lean_inc_ref(v___y_1993_);
lean_inc(v___y_1992_);
lean_inc_ref(v___y_1991_);
v___x_2068_ = lean_apply_5(v_x_1989_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, lean_box(0));
return v___x_2068_;
}
else
{
goto v___jp_2002_;
}
}
else
{
if (v_isExporting_2001_ == 0)
{
goto v___jp_2002_;
}
else
{
lean_object* v___x_2069_; 
lean_inc(v___y_1994_);
lean_inc_ref(v___y_1993_);
lean_inc(v___y_1992_);
lean_inc_ref(v___y_1991_);
v___x_2069_ = lean_apply_5(v_x_1989_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, lean_box(0));
return v___x_2069_;
}
}
v___jp_2002_:
{
lean_object* v___x_2003_; lean_object* v_env_2004_; lean_object* v_nextMacroScope_2005_; lean_object* v_ngen_2006_; lean_object* v_auxDeclNGen_2007_; lean_object* v_traceState_2008_; lean_object* v_recordedDeps_2009_; lean_object* v_messages_2010_; lean_object* v_infoState_2011_; lean_object* v_snapshotTasks_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2066_; 
v___x_2003_ = lean_st_ref_take(v___y_1994_);
v_env_2004_ = lean_ctor_get(v___x_2003_, 0);
v_nextMacroScope_2005_ = lean_ctor_get(v___x_2003_, 1);
v_ngen_2006_ = lean_ctor_get(v___x_2003_, 2);
v_auxDeclNGen_2007_ = lean_ctor_get(v___x_2003_, 3);
v_traceState_2008_ = lean_ctor_get(v___x_2003_, 4);
v_recordedDeps_2009_ = lean_ctor_get(v___x_2003_, 6);
v_messages_2010_ = lean_ctor_get(v___x_2003_, 7);
v_infoState_2011_ = lean_ctor_get(v___x_2003_, 8);
v_snapshotTasks_2012_ = lean_ctor_get(v___x_2003_, 9);
v_isSharedCheck_2066_ = !lean_is_exclusive(v___x_2003_);
if (v_isSharedCheck_2066_ == 0)
{
lean_object* v_unused_2067_; 
v_unused_2067_ = lean_ctor_get(v___x_2003_, 5);
lean_dec(v_unused_2067_);
v___x_2014_ = v___x_2003_;
v_isShared_2015_ = v_isSharedCheck_2066_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_snapshotTasks_2012_);
lean_inc(v_infoState_2011_);
lean_inc(v_messages_2010_);
lean_inc(v_recordedDeps_2009_);
lean_inc(v_traceState_2008_);
lean_inc(v_auxDeclNGen_2007_);
lean_inc(v_ngen_2006_);
lean_inc(v_nextMacroScope_2005_);
lean_inc(v_env_2004_);
lean_dec(v___x_2003_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2066_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2019_; 
v___x_2016_ = l_Lean_Environment_setExporting(v_env_2004_, v_isExporting_1990_);
v___x_2017_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_2015_ == 0)
{
lean_ctor_set(v___x_2014_, 5, v___x_2017_);
lean_ctor_set(v___x_2014_, 0, v___x_2016_);
v___x_2019_ = v___x_2014_;
goto v_reusejp_2018_;
}
else
{
lean_object* v_reuseFailAlloc_2065_; 
v_reuseFailAlloc_2065_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2065_, 0, v___x_2016_);
lean_ctor_set(v_reuseFailAlloc_2065_, 1, v_nextMacroScope_2005_);
lean_ctor_set(v_reuseFailAlloc_2065_, 2, v_ngen_2006_);
lean_ctor_set(v_reuseFailAlloc_2065_, 3, v_auxDeclNGen_2007_);
lean_ctor_set(v_reuseFailAlloc_2065_, 4, v_traceState_2008_);
lean_ctor_set(v_reuseFailAlloc_2065_, 5, v___x_2017_);
lean_ctor_set(v_reuseFailAlloc_2065_, 6, v_recordedDeps_2009_);
lean_ctor_set(v_reuseFailAlloc_2065_, 7, v_messages_2010_);
lean_ctor_set(v_reuseFailAlloc_2065_, 8, v_infoState_2011_);
lean_ctor_set(v_reuseFailAlloc_2065_, 9, v_snapshotTasks_2012_);
v___x_2019_ = v_reuseFailAlloc_2065_;
goto v_reusejp_2018_;
}
v_reusejp_2018_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v_mctx_2022_; lean_object* v_zetaDeltaFVarIds_2023_; lean_object* v_postponed_2024_; lean_object* v_diag_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2063_; 
v___x_2020_ = lean_st_ref_put(v___y_1994_, v___x_2019_);
v___x_2021_ = lean_st_ref_take(v___y_1992_);
v_mctx_2022_ = lean_ctor_get(v___x_2021_, 0);
v_zetaDeltaFVarIds_2023_ = lean_ctor_get(v___x_2021_, 2);
v_postponed_2024_ = lean_ctor_get(v___x_2021_, 3);
v_diag_2025_ = lean_ctor_get(v___x_2021_, 4);
v_isSharedCheck_2063_ = !lean_is_exclusive(v___x_2021_);
if (v_isSharedCheck_2063_ == 0)
{
lean_object* v_unused_2064_; 
v_unused_2064_ = lean_ctor_get(v___x_2021_, 1);
lean_dec(v_unused_2064_);
v___x_2027_ = v___x_2021_;
v_isShared_2028_ = v_isSharedCheck_2063_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_diag_2025_);
lean_inc(v_postponed_2024_);
lean_inc(v_zetaDeltaFVarIds_2023_);
lean_inc(v_mctx_2022_);
lean_dec(v___x_2021_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2063_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v___x_2029_; lean_object* v___x_2031_; 
v___x_2029_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2028_ == 0)
{
lean_ctor_set(v___x_2027_, 1, v___x_2029_);
v___x_2031_ = v___x_2027_;
goto v_reusejp_2030_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v_mctx_2022_);
lean_ctor_set(v_reuseFailAlloc_2062_, 1, v___x_2029_);
lean_ctor_set(v_reuseFailAlloc_2062_, 2, v_zetaDeltaFVarIds_2023_);
lean_ctor_set(v_reuseFailAlloc_2062_, 3, v_postponed_2024_);
lean_ctor_set(v_reuseFailAlloc_2062_, 4, v_diag_2025_);
v___x_2031_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2030_;
}
v_reusejp_2030_:
{
lean_object* v___x_2032_; lean_object* v_r_2033_; 
v___x_2032_ = lean_st_ref_put(v___y_1992_, v___x_2031_);
lean_inc(v___y_1994_);
lean_inc_ref(v___y_1993_);
lean_inc(v___y_1992_);
lean_inc_ref(v___y_1991_);
v_r_2033_ = lean_apply_5(v_x_1989_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_, lean_box(0));
if (lean_ptr_tag(v_r_2033_) == 0)
{
lean_object* v_a_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2050_; 
v_a_2034_ = lean_ctor_get(v_r_2033_, 0);
v_isSharedCheck_2050_ = !lean_is_exclusive(v_r_2033_);
if (v_isSharedCheck_2050_ == 0)
{
v___x_2036_ = v_r_2033_;
v_isShared_2037_ = v_isSharedCheck_2050_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_a_2034_);
lean_dec(v_r_2033_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2050_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2039_; 
lean_inc(v_a_2034_);
if (v_isShared_2037_ == 0)
{
lean_ctor_set_tag(v___x_2036_, 1);
v___x_2039_ = v___x_2036_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v_a_2034_);
v___x_2039_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
lean_object* v___x_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2047_; 
v___x_2040_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1994_, v_isExporting_2001_, v___x_2017_, v___y_1992_, v___x_2029_, v___x_2039_);
lean_dec_ref(v___x_2039_);
v_isSharedCheck_2047_ = !lean_is_exclusive(v___x_2040_);
if (v_isSharedCheck_2047_ == 0)
{
lean_object* v_unused_2048_; 
v_unused_2048_ = lean_ctor_get(v___x_2040_, 0);
lean_dec(v_unused_2048_);
v___x_2042_ = v___x_2040_;
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
else
{
lean_dec(v___x_2040_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2047_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v___x_2045_; 
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 0, v_a_2034_);
v___x_2045_ = v___x_2042_;
goto v_reusejp_2044_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_a_2034_);
v___x_2045_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2044_;
}
v_reusejp_2044_:
{
return v___x_2045_;
}
}
}
}
}
else
{
lean_object* v_a_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2060_; 
v_a_2051_ = lean_ctor_get(v_r_2033_, 0);
lean_inc(v_a_2051_);
lean_dec_ref_known(v_r_2033_, 1);
v___x_2052_ = lean_box(0);
v___x_2053_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1994_, v_isExporting_2001_, v___x_2017_, v___y_1992_, v___x_2029_, v___x_2052_);
v_isSharedCheck_2060_ = !lean_is_exclusive(v___x_2053_);
if (v_isSharedCheck_2060_ == 0)
{
lean_object* v_unused_2061_; 
v_unused_2061_ = lean_ctor_get(v___x_2053_, 0);
lean_dec(v_unused_2061_);
v___x_2055_ = v___x_2053_;
v_isShared_2056_ = v_isSharedCheck_2060_;
goto v_resetjp_2054_;
}
else
{
lean_dec(v___x_2053_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2060_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v___x_2058_; 
if (v_isShared_2056_ == 0)
{
lean_ctor_set_tag(v___x_2055_, 1);
lean_ctor_set(v___x_2055_, 0, v_a_2051_);
v___x_2058_ = v___x_2055_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2059_; 
v_reuseFailAlloc_2059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2059_, 0, v_a_2051_);
v___x_2058_ = v_reuseFailAlloc_2059_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
return v___x_2058_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___boxed(lean_object* v_x_2070_, lean_object* v_isExporting_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_){
_start:
{
uint8_t v_isExporting_boxed_2077_; lean_object* v_res_2078_; 
v_isExporting_boxed_2077_ = lean_unbox(v_isExporting_2071_);
v_res_2078_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_x_2070_, v_isExporting_boxed_2077_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_);
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
lean_dec(v___y_2073_);
lean_dec_ref(v___y_2072_);
return v_res_2078_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(lean_object* v_declName_2079_, uint8_t v_s_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_){
_start:
{
lean_object* v___x_2084_; lean_object* v_env_2085_; lean_object* v_nextMacroScope_2086_; lean_object* v_ngen_2087_; lean_object* v_auxDeclNGen_2088_; lean_object* v_traceState_2089_; lean_object* v_recordedDeps_2090_; lean_object* v_messages_2091_; lean_object* v_infoState_2092_; lean_object* v_snapshotTasks_2093_; lean_object* v___x_2095_; uint8_t v_isShared_2096_; uint8_t v_isSharedCheck_2122_; 
v___x_2084_ = lean_st_ref_take(v___y_2082_);
v_env_2085_ = lean_ctor_get(v___x_2084_, 0);
v_nextMacroScope_2086_ = lean_ctor_get(v___x_2084_, 1);
v_ngen_2087_ = lean_ctor_get(v___x_2084_, 2);
v_auxDeclNGen_2088_ = lean_ctor_get(v___x_2084_, 3);
v_traceState_2089_ = lean_ctor_get(v___x_2084_, 4);
v_recordedDeps_2090_ = lean_ctor_get(v___x_2084_, 6);
v_messages_2091_ = lean_ctor_get(v___x_2084_, 7);
v_infoState_2092_ = lean_ctor_get(v___x_2084_, 8);
v_snapshotTasks_2093_ = lean_ctor_get(v___x_2084_, 9);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___x_2084_);
if (v_isSharedCheck_2122_ == 0)
{
lean_object* v_unused_2123_; 
v_unused_2123_ = lean_ctor_get(v___x_2084_, 5);
lean_dec(v_unused_2123_);
v___x_2095_ = v___x_2084_;
v_isShared_2096_ = v_isSharedCheck_2122_;
goto v_resetjp_2094_;
}
else
{
lean_inc(v_snapshotTasks_2093_);
lean_inc(v_infoState_2092_);
lean_inc(v_messages_2091_);
lean_inc(v_recordedDeps_2090_);
lean_inc(v_traceState_2089_);
lean_inc(v_auxDeclNGen_2088_);
lean_inc(v_ngen_2087_);
lean_inc(v_nextMacroScope_2086_);
lean_inc(v_env_2085_);
lean_dec(v___x_2084_);
v___x_2095_ = lean_box(0);
v_isShared_2096_ = v_isSharedCheck_2122_;
goto v_resetjp_2094_;
}
v_resetjp_2094_:
{
uint8_t v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2102_; 
v___x_2097_ = 0;
v___x_2098_ = lean_box(0);
v___x_2099_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_2085_, v_declName_2079_, v_s_2080_, v___x_2097_, v___x_2098_);
v___x_2100_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_2096_ == 0)
{
lean_ctor_set(v___x_2095_, 5, v___x_2100_);
lean_ctor_set(v___x_2095_, 0, v___x_2099_);
v___x_2102_ = v___x_2095_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v___x_2099_);
lean_ctor_set(v_reuseFailAlloc_2121_, 1, v_nextMacroScope_2086_);
lean_ctor_set(v_reuseFailAlloc_2121_, 2, v_ngen_2087_);
lean_ctor_set(v_reuseFailAlloc_2121_, 3, v_auxDeclNGen_2088_);
lean_ctor_set(v_reuseFailAlloc_2121_, 4, v_traceState_2089_);
lean_ctor_set(v_reuseFailAlloc_2121_, 5, v___x_2100_);
lean_ctor_set(v_reuseFailAlloc_2121_, 6, v_recordedDeps_2090_);
lean_ctor_set(v_reuseFailAlloc_2121_, 7, v_messages_2091_);
lean_ctor_set(v_reuseFailAlloc_2121_, 8, v_infoState_2092_);
lean_ctor_set(v_reuseFailAlloc_2121_, 9, v_snapshotTasks_2093_);
v___x_2102_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v_mctx_2105_; lean_object* v_zetaDeltaFVarIds_2106_; lean_object* v_postponed_2107_; lean_object* v_diag_2108_; lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2119_; 
v___x_2103_ = lean_st_ref_put(v___y_2082_, v___x_2102_);
v___x_2104_ = lean_st_ref_take(v___y_2081_);
v_mctx_2105_ = lean_ctor_get(v___x_2104_, 0);
v_zetaDeltaFVarIds_2106_ = lean_ctor_get(v___x_2104_, 2);
v_postponed_2107_ = lean_ctor_get(v___x_2104_, 3);
v_diag_2108_ = lean_ctor_get(v___x_2104_, 4);
v_isSharedCheck_2119_ = !lean_is_exclusive(v___x_2104_);
if (v_isSharedCheck_2119_ == 0)
{
lean_object* v_unused_2120_; 
v_unused_2120_ = lean_ctor_get(v___x_2104_, 1);
lean_dec(v_unused_2120_);
v___x_2110_ = v___x_2104_;
v_isShared_2111_ = v_isSharedCheck_2119_;
goto v_resetjp_2109_;
}
else
{
lean_inc(v_diag_2108_);
lean_inc(v_postponed_2107_);
lean_inc(v_zetaDeltaFVarIds_2106_);
lean_inc(v_mctx_2105_);
lean_dec(v___x_2104_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2119_;
goto v_resetjp_2109_;
}
v_resetjp_2109_:
{
lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2115_; 
v___x_2112_ = lean_box(0);
v___x_2113_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2111_ == 0)
{
lean_ctor_set(v___x_2110_, 1, v___x_2113_);
v___x_2115_ = v___x_2110_;
goto v_reusejp_2114_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v_mctx_2105_);
lean_ctor_set(v_reuseFailAlloc_2118_, 1, v___x_2113_);
lean_ctor_set(v_reuseFailAlloc_2118_, 2, v_zetaDeltaFVarIds_2106_);
lean_ctor_set(v_reuseFailAlloc_2118_, 3, v_postponed_2107_);
lean_ctor_set(v_reuseFailAlloc_2118_, 4, v_diag_2108_);
v___x_2115_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2114_;
}
v_reusejp_2114_:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; 
v___x_2116_ = lean_st_ref_put(v___y_2081_, v___x_2115_);
v___x_2117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2117_, 0, v___x_2112_);
return v___x_2117_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___boxed(lean_object* v_declName_2124_, lean_object* v_s_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
uint8_t v_s_boxed_2129_; lean_object* v_res_2130_; 
v_s_boxed_2129_ = lean_unbox(v_s_2125_);
v_res_2130_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2124_, v_s_boxed_2129_, v___y_2126_, v___y_2127_);
lean_dec(v___y_2127_);
lean_dec(v___y_2126_);
return v_res_2130_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(lean_object* v_declName_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_){
_start:
{
uint8_t v___x_2137_; lean_object* v___x_2138_; 
v___x_2137_ = 0;
v___x_2138_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2131_, v___x_2137_, v___y_2133_, v___y_2135_);
return v___x_2138_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15___boxed(lean_object* v_declName_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_){
_start:
{
lean_object* v_res_2145_; 
v_res_2145_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(v_declName_2139_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
lean_dec(v___y_2143_);
lean_dec_ref(v___y_2142_);
lean_dec(v___y_2141_);
lean_dec_ref(v___y_2140_);
return v_res_2145_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(lean_object* v_constName_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_){
_start:
{
lean_object* v___x_2152_; lean_object* v_env_2153_; uint8_t v___x_2154_; lean_object* v___x_2155_; 
v___x_2152_ = lean_st_ref_get(v___y_2150_);
v_env_2153_ = lean_ctor_get(v___x_2152_, 0);
lean_inc_ref(v_env_2153_);
lean_dec(v___x_2152_);
v___x_2154_ = 0;
v___x_2155_ = l_Lean_Environment_find_x3f(v_env_2153_, v_constName_2146_, v___x_2154_);
lean_dec_ref(v_env_2153_);
if (!lean_is_scalar(v___x_2155_))
{
lean_object* v_val_2157_; lean_object* v___x_2159_; uint8_t v_isShared_2160_; uint8_t v_isSharedCheck_2164_; 
lean_dec(v_constName_2146_);
v_val_2157_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2164_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2164_ == 0)
{
v___x_2159_ = v___x_2155_;
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
else
{
lean_inc(v_val_2157_);
lean_dec(v___x_2155_);
v___x_2159_ = lean_box(0);
v_isShared_2160_ = v_isSharedCheck_2164_;
goto v_resetjp_2158_;
}
v_resetjp_2158_:
{
lean_object* v___x_2162_; 
if (v_isShared_2160_ == 0)
{
lean_ctor_set_tag(v___x_2159_, 0);
v___x_2162_ = v___x_2159_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v_val_2157_);
v___x_2162_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
return v___x_2162_;
}
}
}
else
{
lean_object* v___x_2156_; 
v___x_2156_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_);
return v___x_2156_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0___boxed(lean_object* v_constName_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_){
_start:
{
lean_object* v_res_2171_; 
v_res_2171_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_constName_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_);
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
return v_res_2171_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1(void){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
v___x_2173_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__0));
v___x_2174_ = l_Lean_stringToMessageData(v___x_2173_);
return v___x_2174_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3(void){
_start:
{
lean_object* v___x_2176_; lean_object* v___x_2177_; 
v___x_2176_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__2));
v___x_2177_ = l_Lean_stringToMessageData(v___x_2176_);
return v___x_2177_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5(void){
_start:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; 
v___x_2179_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__4));
v___x_2180_ = l_Lean_stringToMessageData(v___x_2179_);
return v___x_2180_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7(void){
_start:
{
lean_object* v___x_2182_; lean_object* v___x_2183_; 
v___x_2182_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__6));
v___x_2183_ = l_Lean_stringToMessageData(v___x_2182_);
return v___x_2183_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(lean_object* v_attrName_2184_, lean_object* v_declName_2185_, lean_object* v_asyncPrefix_x3f_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_){
_start:
{
lean_object* v___y_2193_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_2186_))
{
lean_object* v_val_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v_val_2207_ = lean_ctor_get(v_asyncPrefix_x3f_2186_, 0);
lean_inc(v_val_2207_);
lean_dec_ref_known(v_asyncPrefix_x3f_2186_, 1);
v___x_2208_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7);
v___x_2209_ = l_Lean_MessageData_ofName(v_val_2207_);
v___x_2210_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2210_, 0, v___x_2208_);
lean_ctor_set(v___x_2210_, 1, v___x_2209_);
v___x_2211_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3);
v___x_2212_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2210_);
lean_ctor_set(v___x_2212_, 1, v___x_2211_);
v___y_2193_ = v___x_2212_;
goto v___jp_2192_;
}
else
{
lean_object* v___x_2206_; 
v___x_2206_ = l_Lean_MessageData_nil;
v___y_2193_ = v___x_2206_;
goto v___jp_2192_;
}
v___jp_2192_:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; uint8_t v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; 
v___x_2194_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1);
v___x_2195_ = l_Lean_MessageData_ofName(v_attrName_2184_);
v___x_2196_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2194_);
lean_ctor_set(v___x_2196_, 1, v___x_2195_);
v___x_2197_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3);
v___x_2198_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2196_);
lean_ctor_set(v___x_2198_, 1, v___x_2197_);
v___x_2199_ = 0;
v___x_2200_ = l_Lean_MessageData_ofConstName(v_declName_2185_, v___x_2199_);
v___x_2201_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2201_, 0, v___x_2198_);
lean_ctor_set(v___x_2201_, 1, v___x_2200_);
v___x_2202_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5);
v___x_2203_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2201_);
lean_ctor_set(v___x_2203_, 1, v___x_2202_);
v___x_2204_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2204_, 0, v___x_2203_);
lean_ctor_set(v___x_2204_, 1, v___y_2193_);
v___x_2205_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_2204_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_);
return v___x_2205_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___boxed(lean_object* v_attrName_2213_, lean_object* v_declName_2214_, lean_object* v_asyncPrefix_x3f_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_){
_start:
{
lean_object* v_res_2221_; 
v_res_2221_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_attrName_2213_, v_declName_2214_, v_asyncPrefix_x3f_2215_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
lean_dec(v___y_2219_);
lean_dec_ref(v___y_2218_);
lean_dec(v___y_2217_);
lean_dec_ref(v___y_2216_);
return v_res_2221_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0(lean_object* v_addEntryFn_2222_, lean_object* v_decl_2223_, lean_object* v_s_2224_){
_start:
{
lean_object* v_importedEntries_2225_; lean_object* v_state_2226_; lean_object* v___x_2228_; uint8_t v_isShared_2229_; uint8_t v_isSharedCheck_2234_; 
v_importedEntries_2225_ = lean_ctor_get(v_s_2224_, 0);
v_state_2226_ = lean_ctor_get(v_s_2224_, 1);
v_isSharedCheck_2234_ = !lean_is_exclusive(v_s_2224_);
if (v_isSharedCheck_2234_ == 0)
{
v___x_2228_ = v_s_2224_;
v_isShared_2229_ = v_isSharedCheck_2234_;
goto v_resetjp_2227_;
}
else
{
lean_inc(v_state_2226_);
lean_inc(v_importedEntries_2225_);
lean_dec(v_s_2224_);
v___x_2228_ = lean_box(0);
v_isShared_2229_ = v_isSharedCheck_2234_;
goto v_resetjp_2227_;
}
v_resetjp_2227_:
{
lean_object* v_state_2230_; lean_object* v___x_2232_; 
v_state_2230_ = lean_apply_2(v_addEntryFn_2222_, v_state_2226_, v_decl_2223_);
if (v_isShared_2229_ == 0)
{
lean_ctor_set(v___x_2228_, 1, v_state_2230_);
v___x_2232_ = v___x_2228_;
goto v_reusejp_2231_;
}
else
{
lean_object* v_reuseFailAlloc_2233_; 
v_reuseFailAlloc_2233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2233_, 0, v_importedEntries_2225_);
lean_ctor_set(v_reuseFailAlloc_2233_, 1, v_state_2230_);
v___x_2232_ = v_reuseFailAlloc_2233_;
goto v_reusejp_2231_;
}
v_reusejp_2231_:
{
return v___x_2232_;
}
}
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1(void){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; 
v___x_2236_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0));
v___x_2237_ = l_Lean_stringToMessageData(v___x_2236_);
return v___x_2237_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(lean_object* v_attrName_2238_, lean_object* v_declName_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_){
_start:
{
lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2249_; uint8_t v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2245_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1);
v___x_2246_ = l_Lean_MessageData_ofName(v_attrName_2238_);
v___x_2247_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2245_);
lean_ctor_set(v___x_2247_, 1, v___x_2246_);
v___x_2248_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3);
v___x_2249_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2249_, 0, v___x_2247_);
lean_ctor_set(v___x_2249_, 1, v___x_2248_);
v___x_2250_ = 0;
v___x_2251_ = l_Lean_MessageData_ofConstName(v_declName_2239_, v___x_2250_);
v___x_2252_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2252_, 0, v___x_2249_);
lean_ctor_set(v___x_2252_, 1, v___x_2251_);
v___x_2253_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1);
v___x_2254_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2252_);
lean_ctor_set(v___x_2254_, 1, v___x_2253_);
v___x_2255_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_2254_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___boxed(lean_object* v_attrName_2256_, lean_object* v_declName_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_){
_start:
{
lean_object* v_res_2263_; 
v_res_2263_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_attrName_2256_, v_declName_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
return v_res_2263_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(lean_object* v_attr_2264_, lean_object* v_decl_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_){
_start:
{
lean_object* v___y_2272_; lean_object* v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2277_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v___x_2326_; lean_object* v_env_2327_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; lean_object* v___x_2342_; 
v___x_2326_ = lean_st_ref_get(v___y_2269_);
v_env_2327_ = lean_ctor_get(v___x_2326_, 0);
lean_inc_ref(v_env_2327_);
lean_dec(v___x_2326_);
v___x_2342_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2327_, v_decl_2265_);
if (!lean_is_scalar(v___x_2342_))
{
lean_object* v_attr_2343_; lean_object* v_toAttributeImplCore_2344_; lean_object* v_name_2345_; lean_object* v___x_2346_; 
lean_dec_ref_known(v___x_2342_, 1);
lean_dec_ref(v_env_2327_);
v_attr_2343_ = lean_ctor_get(v_attr_2264_, 0);
lean_inc_ref(v_attr_2343_);
lean_dec_ref(v_attr_2264_);
v_toAttributeImplCore_2344_ = lean_ctor_get(v_attr_2343_, 0);
lean_inc_ref(v_toAttributeImplCore_2344_);
lean_dec_ref(v_attr_2343_);
v_name_2345_ = lean_ctor_get(v_toAttributeImplCore_2344_, 1);
lean_inc(v_name_2345_);
lean_dec_ref(v_toAttributeImplCore_2344_);
v___x_2346_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_name_2345_, v_decl_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_);
return v___x_2346_;
}
else
{
v___y_2329_ = v___y_2266_;
v___y_2330_ = v___y_2267_;
v___y_2331_ = v___y_2268_;
v___y_2332_ = v___y_2269_;
goto v___jp_2328_;
}
v___jp_2271_:
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v_mctx_2287_; lean_object* v_zetaDeltaFVarIds_2288_; lean_object* v_postponed_2289_; lean_object* v_diag_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2301_; 
v___x_2283_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
v___x_2284_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2284_, 0, v___y_2282_);
lean_ctor_set(v___x_2284_, 1, v___y_2279_);
lean_ctor_set(v___x_2284_, 2, v___y_2278_);
lean_ctor_set(v___x_2284_, 3, v___y_2276_);
lean_ctor_set(v___x_2284_, 4, v___y_2275_);
lean_ctor_set(v___x_2284_, 5, v___x_2283_);
lean_ctor_set(v___x_2284_, 6, v___y_2274_);
lean_ctor_set(v___x_2284_, 7, v___y_2273_);
lean_ctor_set(v___x_2284_, 8, v___y_2277_);
lean_ctor_set(v___x_2284_, 9, v___y_2281_);
v___x_2285_ = lean_st_ref_put(v___y_2272_, v___x_2284_);
v___x_2286_ = lean_st_ref_take(v___y_2280_);
v_mctx_2287_ = lean_ctor_get(v___x_2286_, 0);
v_zetaDeltaFVarIds_2288_ = lean_ctor_get(v___x_2286_, 2);
v_postponed_2289_ = lean_ctor_get(v___x_2286_, 3);
v_diag_2290_ = lean_ctor_get(v___x_2286_, 4);
v_isSharedCheck_2301_ = !lean_is_exclusive(v___x_2286_);
if (v_isSharedCheck_2301_ == 0)
{
lean_object* v_unused_2302_; 
v_unused_2302_ = lean_ctor_get(v___x_2286_, 1);
lean_dec(v_unused_2302_);
v___x_2292_ = v___x_2286_;
v_isShared_2293_ = v_isSharedCheck_2301_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_diag_2290_);
lean_inc(v_postponed_2289_);
lean_inc(v_zetaDeltaFVarIds_2288_);
lean_inc(v_mctx_2287_);
lean_dec(v___x_2286_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2301_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2297_; 
v___x_2294_ = lean_box(0);
v___x_2295_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 1, v___x_2295_);
v___x_2297_ = v___x_2292_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v_mctx_2287_);
lean_ctor_set(v_reuseFailAlloc_2300_, 1, v___x_2295_);
lean_ctor_set(v_reuseFailAlloc_2300_, 2, v_zetaDeltaFVarIds_2288_);
lean_ctor_set(v_reuseFailAlloc_2300_, 3, v_postponed_2289_);
lean_ctor_set(v_reuseFailAlloc_2300_, 4, v_diag_2290_);
v___x_2297_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; 
v___x_2298_ = lean_st_ref_put(v___y_2280_, v___x_2297_);
v___x_2299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2294_);
return v___x_2299_;
}
}
}
v___jp_2303_:
{
lean_object* v___x_2306_; lean_object* v_ext_2307_; lean_object* v_toEnvExtension_2308_; lean_object* v_env_2309_; lean_object* v_nextMacroScope_2310_; lean_object* v_ngen_2311_; lean_object* v_auxDeclNGen_2312_; lean_object* v_traceState_2313_; lean_object* v_recordedDeps_2314_; lean_object* v_messages_2315_; lean_object* v_infoState_2316_; lean_object* v_snapshotTasks_2317_; lean_object* v_addEntryFn_2318_; lean_object* v_asyncMode_2319_; uint8_t v_logWrites_2320_; lean_object* v___f_2321_; uint8_t v___x_2322_; 
v___x_2306_ = lean_st_ref_take(v___y_2305_);
v_ext_2307_ = lean_ctor_get(v_attr_2264_, 1);
lean_inc_ref(v_ext_2307_);
lean_dec_ref(v_attr_2264_);
v_toEnvExtension_2308_ = lean_ctor_get(v_ext_2307_, 0);
lean_inc_ref(v_toEnvExtension_2308_);
v_env_2309_ = lean_ctor_get(v___x_2306_, 0);
lean_inc_ref(v_env_2309_);
v_nextMacroScope_2310_ = lean_ctor_get(v___x_2306_, 1);
lean_inc(v_nextMacroScope_2310_);
v_ngen_2311_ = lean_ctor_get(v___x_2306_, 2);
lean_inc_ref(v_ngen_2311_);
v_auxDeclNGen_2312_ = lean_ctor_get(v___x_2306_, 3);
lean_inc_ref(v_auxDeclNGen_2312_);
v_traceState_2313_ = lean_ctor_get(v___x_2306_, 4);
lean_inc_ref(v_traceState_2313_);
v_recordedDeps_2314_ = lean_ctor_get(v___x_2306_, 6);
lean_inc_ref(v_recordedDeps_2314_);
v_messages_2315_ = lean_ctor_get(v___x_2306_, 7);
lean_inc_ref(v_messages_2315_);
v_infoState_2316_ = lean_ctor_get(v___x_2306_, 8);
lean_inc_ref(v_infoState_2316_);
v_snapshotTasks_2317_ = lean_ctor_get(v___x_2306_, 9);
lean_inc_ref(v_snapshotTasks_2317_);
lean_dec(v___x_2306_);
v_addEntryFn_2318_ = lean_ctor_get(v_ext_2307_, 3);
lean_inc(v_addEntryFn_2318_);
lean_dec_ref(v_ext_2307_);
v_asyncMode_2319_ = lean_ctor_get(v_toEnvExtension_2308_, 2);
lean_inc(v_asyncMode_2319_);
v_logWrites_2320_ = lean_ctor_get_uint8(v_toEnvExtension_2308_, sizeof(void*)*6);
lean_inc(v_decl_2265_);
v___f_2321_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0), 3, 2);
lean_closure_set(v___f_2321_, 0, v_addEntryFn_2318_);
lean_closure_set(v___f_2321_, 1, v_decl_2265_);
v___x_2322_ = 1;
if (v_logWrites_2320_ == 0)
{
lean_object* v___x_2323_; 
v___x_2323_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2308_, v_env_2309_, v___f_2321_, v_asyncMode_2319_, v_decl_2265_, v___x_2322_);
lean_dec(v_asyncMode_2319_);
v___y_2272_ = v___y_2305_;
v___y_2273_ = v_messages_2315_;
v___y_2274_ = v_recordedDeps_2314_;
v___y_2275_ = v_traceState_2313_;
v___y_2276_ = v_auxDeclNGen_2312_;
v___y_2277_ = v_infoState_2316_;
v___y_2278_ = v_ngen_2311_;
v___y_2279_ = v_nextMacroScope_2310_;
v___y_2280_ = v___y_2304_;
v___y_2281_ = v_snapshotTasks_2317_;
v___y_2282_ = v___x_2323_;
goto v___jp_2271_;
}
else
{
lean_object* v___x_2324_; lean_object* v___x_2325_; 
lean_inc_ref(v_toEnvExtension_2308_);
v___x_2324_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2308_, v_env_2309_);
lean_dec_ref(v_env_2309_);
v___x_2325_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2308_, v___x_2324_, v___f_2321_, v_asyncMode_2319_, v_decl_2265_, v___x_2322_);
lean_dec(v_asyncMode_2319_);
v___y_2272_ = v___y_2305_;
v___y_2273_ = v_messages_2315_;
v___y_2274_ = v_recordedDeps_2314_;
v___y_2275_ = v_traceState_2313_;
v___y_2276_ = v_auxDeclNGen_2312_;
v___y_2277_ = v_infoState_2316_;
v___y_2278_ = v_ngen_2311_;
v___y_2279_ = v_nextMacroScope_2310_;
v___y_2280_ = v___y_2304_;
v___y_2281_ = v_snapshotTasks_2317_;
v___y_2282_ = v___x_2325_;
goto v___jp_2271_;
}
}
v___jp_2328_:
{
lean_object* v_ext_2333_; lean_object* v_toEnvExtension_2334_; lean_object* v_attr_2335_; lean_object* v_asyncMode_2336_; uint8_t v___x_2337_; 
v_ext_2333_ = lean_ctor_get(v_attr_2264_, 1);
v_toEnvExtension_2334_ = lean_ctor_get(v_ext_2333_, 0);
v_attr_2335_ = lean_ctor_get(v_attr_2264_, 0);
v_asyncMode_2336_ = lean_ctor_get(v_toEnvExtension_2334_, 2);
lean_inc(v_decl_2265_);
lean_inc_ref(v_env_2327_);
v___x_2337_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2327_, v_decl_2265_, v_asyncMode_2336_);
if (v___x_2337_ == 0)
{
lean_object* v_toAttributeImplCore_2338_; lean_object* v_name_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; 
lean_inc_ref(v_attr_2335_);
lean_dec_ref(v_attr_2264_);
v_toAttributeImplCore_2338_ = lean_ctor_get(v_attr_2335_, 0);
lean_inc_ref(v_toAttributeImplCore_2338_);
lean_dec_ref(v_attr_2335_);
v_name_2339_ = lean_ctor_get(v_toAttributeImplCore_2338_, 1);
lean_inc(v_name_2339_);
lean_dec_ref(v_toAttributeImplCore_2338_);
v___x_2340_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2327_);
v___x_2341_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_name_2339_, v_decl_2265_, v___x_2340_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_);
return v___x_2341_;
}
else
{
lean_dec_ref(v_env_2327_);
v___y_2304_ = v___y_2330_;
v___y_2305_ = v___y_2332_;
goto v___jp_2303_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___boxed(lean_object* v_attr_2347_, lean_object* v_decl_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v_attr_2347_, v_decl_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_);
lean_dec(v___y_2352_);
lean_dec_ref(v___y_2351_);
lean_dec(v___y_2350_);
lean_dec_ref(v___y_2349_);
return v_res_2354_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtorHet___closed__3(void){
_start:
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; 
v___x_2358_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__2));
v___x_2359_ = lean_unsigned_to_nat(58u);
v___x_2360_ = lean_unsigned_to_nat(33u);
v___x_2361_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__1));
v___x_2362_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_2363_ = l_mkPanicMessageWithDecl(v___x_2362_, v___x_2361_, v___x_2360_, v___x_2359_, v___x_2358_);
return v___x_2363_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtorHet___closed__5(void){
_start:
{
lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; 
v___x_2365_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__4));
v___x_2366_ = lean_unsigned_to_nat(60u);
v___x_2367_ = lean_unsigned_to_nat(30u);
v___x_2368_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__1));
v___x_2369_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_2370_ = l_mkPanicMessageWithDecl(v___x_2369_, v___x_2368_, v___x_2367_, v___x_2366_, v___x_2365_);
return v___x_2370_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet(lean_object* v_declName_2371_, lean_object* v_indName_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_){
_start:
{
lean_object* v___x_2378_; 
lean_inc(v_indName_2372_);
v___x_2378_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_indName_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
if (lean_ptr_tag(v___x_2378_) == 0)
{
lean_object* v_a_2379_; 
v_a_2379_ = lean_ctor_get(v___x_2378_, 0);
lean_inc(v_a_2379_);
lean_dec_ref_known(v___x_2378_, 1);
if (lean_obj_tag(v_a_2379_) == 5)
{
lean_object* v_val_2380_; lean_object* v___x_2382_; uint8_t v_isShared_2383_; uint8_t v_isSharedCheck_2570_; 
v_val_2380_ = lean_ctor_get(v_a_2379_, 0);
v_isSharedCheck_2570_ = !lean_is_exclusive(v_a_2379_);
if (v_isSharedCheck_2570_ == 0)
{
v___x_2382_ = v_a_2379_;
v_isShared_2383_ = v_isSharedCheck_2570_;
goto v_resetjp_2381_;
}
else
{
lean_inc(v_val_2380_);
lean_dec(v_a_2379_);
v___x_2382_ = lean_box(0);
v_isShared_2383_ = v_isSharedCheck_2570_;
goto v_resetjp_2381_;
}
v_resetjp_2381_:
{
lean_object* v___x_2384_; lean_object* v___x_2385_; 
lean_inc(v_indName_2372_);
v___x_2384_ = l_Lean_mkCasesOnName(v_indName_2372_);
lean_inc(v___x_2384_);
v___x_2385_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v___x_2384_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
if (lean_ptr_tag(v___x_2385_) == 0)
{
lean_object* v_a_2386_; lean_object* v_name_2387_; lean_object* v_levelParams_2388_; lean_object* v_type_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; 
v_a_2386_ = lean_ctor_get(v___x_2385_, 0);
lean_inc(v_a_2386_);
lean_dec_ref_known(v___x_2385_, 1);
v_name_2387_ = lean_ctor_get(v_a_2386_, 0);
lean_inc(v_name_2387_);
v_levelParams_2388_ = lean_ctor_get(v_a_2386_, 1);
lean_inc_n(v_levelParams_2388_, 2);
v_type_2389_ = lean_ctor_get(v_a_2386_, 2);
lean_inc_ref(v_type_2389_);
lean_dec(v_a_2386_);
v___x_2390_ = lean_box(0);
v___x_2391_ = l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(v_levelParams_2388_, v___x_2390_);
if (lean_obj_tag(v___x_2391_) == 1)
{
lean_object* v_head_2392_; lean_object* v_tail_2393_; lean_object* v_numParams_2394_; lean_object* v_numIndices_2395_; lean_object* v_ctors_2396_; lean_object* v___f_2397_; lean_object* v___x_2399_; 
v_head_2392_ = lean_ctor_get(v___x_2391_, 0);
lean_inc(v_head_2392_);
v_tail_2393_ = lean_ctor_get(v___x_2391_, 1);
lean_inc(v_tail_2393_);
v_numParams_2394_ = lean_ctor_get(v_val_2380_, 1);
lean_inc_n(v_numParams_2394_, 2);
v_numIndices_2395_ = lean_ctor_get(v_val_2380_, 2);
lean_inc(v_numIndices_2395_);
v_ctors_2396_ = lean_ctor_get(v_val_2380_, 4);
lean_inc(v_ctors_2396_);
v___f_2397_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__6___boxed), 17, 10);
lean_closure_set(v___f_2397_, 0, v_numIndices_2395_);
lean_closure_set(v___f_2397_, 1, v_head_2392_);
lean_closure_set(v___f_2397_, 2, v_ctors_2396_);
lean_closure_set(v___f_2397_, 3, v_indName_2372_);
lean_closure_set(v___f_2397_, 4, v_tail_2393_);
lean_closure_set(v___f_2397_, 5, v_name_2387_);
lean_closure_set(v___f_2397_, 6, v___x_2391_);
lean_closure_set(v___f_2397_, 7, v_numParams_2394_);
lean_closure_set(v___f_2397_, 8, v_val_2380_);
lean_closure_set(v___f_2397_, 9, v___x_2384_);
if (v_isShared_2383_ == 0)
{
lean_ctor_set_tag(v___x_2382_, 1);
lean_ctor_set(v___x_2382_, 0, v_numParams_2394_);
v___x_2399_ = v___x_2382_;
goto v_reusejp_2398_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v_numParams_2394_);
v___x_2399_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2398_;
}
v_reusejp_2398_:
{
uint8_t v___x_2400_; lean_object* v___x_2401_; 
v___x_2400_ = 0;
v___x_2401_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_2389_, v___x_2399_, v___f_2397_, v___x_2400_, v___x_2400_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
if (lean_ptr_tag(v___x_2401_) == 0)
{
lean_object* v_a_2402_; lean_object* v___x_2403_; lean_object* v___f_2404_; uint8_t v___y_2406_; uint8_t v___x_2549_; 
v_a_2402_ = lean_ctor_get(v___x_2401_, 0);
lean_inc(v_a_2402_);
lean_dec_ref_known(v___x_2401_, 1);
v___x_2403_ = lean_box(v___x_2400_);
lean_inc(v_declName_2371_);
v___f_2404_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__7___boxed), 9, 4);
lean_closure_set(v___f_2404_, 0, v_a_2402_);
lean_closure_set(v___f_2404_, 1, v_declName_2371_);
lean_closure_set(v___f_2404_, 2, v_levelParams_2388_);
lean_closure_set(v___f_2404_, 3, v___x_2403_);
v___x_2549_ = l_Lean_isPrivateName(v_declName_2371_);
if (v___x_2549_ == 0)
{
uint8_t v___x_2550_; 
v___x_2550_ = 1;
v___y_2406_ = v___x_2550_;
goto v___jp_2405_;
}
else
{
v___y_2406_ = v___x_2400_;
goto v___jp_2405_;
}
v___jp_2405_:
{
lean_object* v___x_2407_; 
v___x_2407_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v___f_2404_, v___y_2406_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
if (lean_ptr_tag(v___x_2407_) == 0)
{
lean_object* v___x_2408_; lean_object* v_env_2409_; lean_object* v_nextMacroScope_2410_; lean_object* v_ngen_2411_; lean_object* v_auxDeclNGen_2412_; lean_object* v_traceState_2413_; lean_object* v_recordedDeps_2414_; lean_object* v_messages_2415_; lean_object* v_infoState_2416_; lean_object* v_snapshotTasks_2417_; lean_object* v___x_2419_; uint8_t v_isShared_2420_; uint8_t v_isSharedCheck_2547_; 
lean_dec_ref_known(v___x_2407_, 1);
v___x_2408_ = lean_st_ref_take(v_a_2376_);
v_env_2409_ = lean_ctor_get(v___x_2408_, 0);
v_nextMacroScope_2410_ = lean_ctor_get(v___x_2408_, 1);
v_ngen_2411_ = lean_ctor_get(v___x_2408_, 2);
v_auxDeclNGen_2412_ = lean_ctor_get(v___x_2408_, 3);
v_traceState_2413_ = lean_ctor_get(v___x_2408_, 4);
v_recordedDeps_2414_ = lean_ctor_get(v___x_2408_, 6);
v_messages_2415_ = lean_ctor_get(v___x_2408_, 7);
v_infoState_2416_ = lean_ctor_get(v___x_2408_, 8);
v_snapshotTasks_2417_ = lean_ctor_get(v___x_2408_, 9);
v_isSharedCheck_2547_ = !lean_is_exclusive(v___x_2408_);
if (v_isSharedCheck_2547_ == 0)
{
lean_object* v_unused_2548_; 
v_unused_2548_ = lean_ctor_get(v___x_2408_, 5);
lean_dec(v_unused_2548_);
v___x_2419_ = v___x_2408_;
v_isShared_2420_ = v_isSharedCheck_2547_;
goto v_resetjp_2418_;
}
else
{
lean_inc(v_snapshotTasks_2417_);
lean_inc(v_infoState_2416_);
lean_inc(v_messages_2415_);
lean_inc(v_recordedDeps_2414_);
lean_inc(v_traceState_2413_);
lean_inc(v_auxDeclNGen_2412_);
lean_inc(v_ngen_2411_);
lean_inc(v_nextMacroScope_2410_);
lean_inc(v_env_2409_);
lean_dec(v___x_2408_);
v___x_2419_ = lean_box(0);
v_isShared_2420_ = v_isSharedCheck_2547_;
goto v_resetjp_2418_;
}
v_resetjp_2418_:
{
lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2424_; 
lean_inc(v_declName_2371_);
v___x_2421_ = l_Lean_Meta_markMatcherLike(v_env_2409_, v_declName_2371_);
v___x_2422_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_2420_ == 0)
{
lean_ctor_set(v___x_2419_, 5, v___x_2422_);
lean_ctor_set(v___x_2419_, 0, v___x_2421_);
v___x_2424_ = v___x_2419_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2546_; 
v_reuseFailAlloc_2546_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2546_, 0, v___x_2421_);
lean_ctor_set(v_reuseFailAlloc_2546_, 1, v_nextMacroScope_2410_);
lean_ctor_set(v_reuseFailAlloc_2546_, 2, v_ngen_2411_);
lean_ctor_set(v_reuseFailAlloc_2546_, 3, v_auxDeclNGen_2412_);
lean_ctor_set(v_reuseFailAlloc_2546_, 4, v_traceState_2413_);
lean_ctor_set(v_reuseFailAlloc_2546_, 5, v___x_2422_);
lean_ctor_set(v_reuseFailAlloc_2546_, 6, v_recordedDeps_2414_);
lean_ctor_set(v_reuseFailAlloc_2546_, 7, v_messages_2415_);
lean_ctor_set(v_reuseFailAlloc_2546_, 8, v_infoState_2416_);
lean_ctor_set(v_reuseFailAlloc_2546_, 9, v_snapshotTasks_2417_);
v___x_2424_ = v_reuseFailAlloc_2546_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v_mctx_2427_; lean_object* v_zetaDeltaFVarIds_2428_; lean_object* v_postponed_2429_; lean_object* v_diag_2430_; lean_object* v___x_2432_; uint8_t v_isShared_2433_; uint8_t v_isSharedCheck_2544_; 
v___x_2425_ = lean_st_ref_put(v_a_2376_, v___x_2424_);
v___x_2426_ = lean_st_ref_take(v_a_2374_);
v_mctx_2427_ = lean_ctor_get(v___x_2426_, 0);
v_zetaDeltaFVarIds_2428_ = lean_ctor_get(v___x_2426_, 2);
v_postponed_2429_ = lean_ctor_get(v___x_2426_, 3);
v_diag_2430_ = lean_ctor_get(v___x_2426_, 4);
v_isSharedCheck_2544_ = !lean_is_exclusive(v___x_2426_);
if (v_isSharedCheck_2544_ == 0)
{
lean_object* v_unused_2545_; 
v_unused_2545_ = lean_ctor_get(v___x_2426_, 1);
lean_dec(v_unused_2545_);
v___x_2432_ = v___x_2426_;
v_isShared_2433_ = v_isSharedCheck_2544_;
goto v_resetjp_2431_;
}
else
{
lean_inc(v_diag_2430_);
lean_inc(v_postponed_2429_);
lean_inc(v_zetaDeltaFVarIds_2428_);
lean_inc(v_mctx_2427_);
lean_dec(v___x_2426_);
v___x_2432_ = lean_box(0);
v_isShared_2433_ = v_isSharedCheck_2544_;
goto v_resetjp_2431_;
}
v_resetjp_2431_:
{
lean_object* v___x_2434_; lean_object* v___x_2436_; 
v___x_2434_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2433_ == 0)
{
lean_ctor_set(v___x_2432_, 1, v___x_2434_);
v___x_2436_ = v___x_2432_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2543_; 
v_reuseFailAlloc_2543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2543_, 0, v_mctx_2427_);
lean_ctor_set(v_reuseFailAlloc_2543_, 1, v___x_2434_);
lean_ctor_set(v_reuseFailAlloc_2543_, 2, v_zetaDeltaFVarIds_2428_);
lean_ctor_set(v_reuseFailAlloc_2543_, 3, v_postponed_2429_);
lean_ctor_set(v_reuseFailAlloc_2543_, 4, v_diag_2430_);
v___x_2436_ = v_reuseFailAlloc_2543_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v_env_2439_; lean_object* v_nextMacroScope_2440_; lean_object* v_ngen_2441_; lean_object* v_auxDeclNGen_2442_; lean_object* v_traceState_2443_; lean_object* v_recordedDeps_2444_; lean_object* v_messages_2445_; lean_object* v_infoState_2446_; lean_object* v_snapshotTasks_2447_; lean_object* v___x_2449_; uint8_t v_isShared_2450_; uint8_t v_isSharedCheck_2541_; 
v___x_2437_ = lean_st_ref_put(v_a_2374_, v___x_2436_);
v___x_2438_ = lean_st_ref_take(v_a_2376_);
v_env_2439_ = lean_ctor_get(v___x_2438_, 0);
v_nextMacroScope_2440_ = lean_ctor_get(v___x_2438_, 1);
v_ngen_2441_ = lean_ctor_get(v___x_2438_, 2);
v_auxDeclNGen_2442_ = lean_ctor_get(v___x_2438_, 3);
v_traceState_2443_ = lean_ctor_get(v___x_2438_, 4);
v_recordedDeps_2444_ = lean_ctor_get(v___x_2438_, 6);
v_messages_2445_ = lean_ctor_get(v___x_2438_, 7);
v_infoState_2446_ = lean_ctor_get(v___x_2438_, 8);
v_snapshotTasks_2447_ = lean_ctor_get(v___x_2438_, 9);
v_isSharedCheck_2541_ = !lean_is_exclusive(v___x_2438_);
if (v_isSharedCheck_2541_ == 0)
{
lean_object* v_unused_2542_; 
v_unused_2542_ = lean_ctor_get(v___x_2438_, 5);
lean_dec(v_unused_2542_);
v___x_2449_ = v___x_2438_;
v_isShared_2450_ = v_isSharedCheck_2541_;
goto v_resetjp_2448_;
}
else
{
lean_inc(v_snapshotTasks_2447_);
lean_inc(v_infoState_2446_);
lean_inc(v_messages_2445_);
lean_inc(v_recordedDeps_2444_);
lean_inc(v_traceState_2443_);
lean_inc(v_auxDeclNGen_2442_);
lean_inc(v_ngen_2441_);
lean_inc(v_nextMacroScope_2440_);
lean_inc(v_env_2439_);
lean_dec(v___x_2438_);
v___x_2449_ = lean_box(0);
v_isShared_2450_ = v_isSharedCheck_2541_;
goto v_resetjp_2448_;
}
v_resetjp_2448_:
{
lean_object* v___x_2451_; lean_object* v___x_2453_; 
lean_inc(v_declName_2371_);
v___x_2451_ = l_Lean_markAuxRecursor(v_env_2439_, v_declName_2371_);
if (v_isShared_2450_ == 0)
{
lean_ctor_set(v___x_2449_, 5, v___x_2422_);
lean_ctor_set(v___x_2449_, 0, v___x_2451_);
v___x_2453_ = v___x_2449_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v___x_2451_);
lean_ctor_set(v_reuseFailAlloc_2540_, 1, v_nextMacroScope_2440_);
lean_ctor_set(v_reuseFailAlloc_2540_, 2, v_ngen_2441_);
lean_ctor_set(v_reuseFailAlloc_2540_, 3, v_auxDeclNGen_2442_);
lean_ctor_set(v_reuseFailAlloc_2540_, 4, v_traceState_2443_);
lean_ctor_set(v_reuseFailAlloc_2540_, 5, v___x_2422_);
lean_ctor_set(v_reuseFailAlloc_2540_, 6, v_recordedDeps_2444_);
lean_ctor_set(v_reuseFailAlloc_2540_, 7, v_messages_2445_);
lean_ctor_set(v_reuseFailAlloc_2540_, 8, v_infoState_2446_);
lean_ctor_set(v_reuseFailAlloc_2540_, 9, v_snapshotTasks_2447_);
v___x_2453_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v_mctx_2456_; lean_object* v_zetaDeltaFVarIds_2457_; lean_object* v_postponed_2458_; lean_object* v_diag_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2538_; 
v___x_2454_ = lean_st_ref_put(v_a_2376_, v___x_2453_);
v___x_2455_ = lean_st_ref_take(v_a_2374_);
v_mctx_2456_ = lean_ctor_get(v___x_2455_, 0);
v_zetaDeltaFVarIds_2457_ = lean_ctor_get(v___x_2455_, 2);
v_postponed_2458_ = lean_ctor_get(v___x_2455_, 3);
v_diag_2459_ = lean_ctor_get(v___x_2455_, 4);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2455_);
if (v_isSharedCheck_2538_ == 0)
{
lean_object* v_unused_2539_; 
v_unused_2539_ = lean_ctor_get(v___x_2455_, 1);
lean_dec(v_unused_2539_);
v___x_2461_ = v___x_2455_;
v_isShared_2462_ = v_isSharedCheck_2538_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_diag_2459_);
lean_inc(v_postponed_2458_);
lean_inc(v_zetaDeltaFVarIds_2457_);
lean_inc(v_mctx_2456_);
lean_dec(v___x_2455_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2538_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2464_; 
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 1, v___x_2434_);
v___x_2464_ = v___x_2461_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_mctx_2456_);
lean_ctor_set(v_reuseFailAlloc_2537_, 1, v___x_2434_);
lean_ctor_set(v_reuseFailAlloc_2537_, 2, v_zetaDeltaFVarIds_2457_);
lean_ctor_set(v_reuseFailAlloc_2537_, 3, v_postponed_2458_);
lean_ctor_set(v_reuseFailAlloc_2537_, 4, v_diag_2459_);
v___x_2464_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v_env_2467_; lean_object* v_nextMacroScope_2468_; lean_object* v_ngen_2469_; lean_object* v_auxDeclNGen_2470_; lean_object* v_traceState_2471_; lean_object* v_recordedDeps_2472_; lean_object* v_messages_2473_; lean_object* v_infoState_2474_; lean_object* v_snapshotTasks_2475_; lean_object* v___x_2477_; uint8_t v_isShared_2478_; uint8_t v_isSharedCheck_2535_; 
v___x_2465_ = lean_st_ref_put(v_a_2374_, v___x_2464_);
v___x_2466_ = lean_st_ref_take(v_a_2376_);
v_env_2467_ = lean_ctor_get(v___x_2466_, 0);
v_nextMacroScope_2468_ = lean_ctor_get(v___x_2466_, 1);
v_ngen_2469_ = lean_ctor_get(v___x_2466_, 2);
v_auxDeclNGen_2470_ = lean_ctor_get(v___x_2466_, 3);
v_traceState_2471_ = lean_ctor_get(v___x_2466_, 4);
v_recordedDeps_2472_ = lean_ctor_get(v___x_2466_, 6);
v_messages_2473_ = lean_ctor_get(v___x_2466_, 7);
v_infoState_2474_ = lean_ctor_get(v___x_2466_, 8);
v_snapshotTasks_2475_ = lean_ctor_get(v___x_2466_, 9);
v_isSharedCheck_2535_ = !lean_is_exclusive(v___x_2466_);
if (v_isSharedCheck_2535_ == 0)
{
lean_object* v_unused_2536_; 
v_unused_2536_ = lean_ctor_get(v___x_2466_, 5);
lean_dec(v_unused_2536_);
v___x_2477_ = v___x_2466_;
v_isShared_2478_ = v_isSharedCheck_2535_;
goto v_resetjp_2476_;
}
else
{
lean_inc(v_snapshotTasks_2475_);
lean_inc(v_infoState_2474_);
lean_inc(v_messages_2473_);
lean_inc(v_recordedDeps_2472_);
lean_inc(v_traceState_2471_);
lean_inc(v_auxDeclNGen_2470_);
lean_inc(v_ngen_2469_);
lean_inc(v_nextMacroScope_2468_);
lean_inc(v_env_2467_);
lean_dec(v___x_2466_);
v___x_2477_ = lean_box(0);
v_isShared_2478_ = v_isSharedCheck_2535_;
goto v_resetjp_2476_;
}
v_resetjp_2476_:
{
lean_object* v___x_2479_; lean_object* v___x_2481_; 
lean_inc(v_declName_2371_);
v___x_2479_ = l_Lean_Meta_addToCompletionBlackList(v_env_2467_, v_declName_2371_);
if (v_isShared_2478_ == 0)
{
lean_ctor_set(v___x_2477_, 5, v___x_2422_);
lean_ctor_set(v___x_2477_, 0, v___x_2479_);
v___x_2481_ = v___x_2477_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v___x_2479_);
lean_ctor_set(v_reuseFailAlloc_2534_, 1, v_nextMacroScope_2468_);
lean_ctor_set(v_reuseFailAlloc_2534_, 2, v_ngen_2469_);
lean_ctor_set(v_reuseFailAlloc_2534_, 3, v_auxDeclNGen_2470_);
lean_ctor_set(v_reuseFailAlloc_2534_, 4, v_traceState_2471_);
lean_ctor_set(v_reuseFailAlloc_2534_, 5, v___x_2422_);
lean_ctor_set(v_reuseFailAlloc_2534_, 6, v_recordedDeps_2472_);
lean_ctor_set(v_reuseFailAlloc_2534_, 7, v_messages_2473_);
lean_ctor_set(v_reuseFailAlloc_2534_, 8, v_infoState_2474_);
lean_ctor_set(v_reuseFailAlloc_2534_, 9, v_snapshotTasks_2475_);
v___x_2481_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v_mctx_2484_; lean_object* v_zetaDeltaFVarIds_2485_; lean_object* v_postponed_2486_; lean_object* v_diag_2487_; lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2532_; 
v___x_2482_ = lean_st_ref_put(v_a_2376_, v___x_2481_);
v___x_2483_ = lean_st_ref_take(v_a_2374_);
v_mctx_2484_ = lean_ctor_get(v___x_2483_, 0);
v_zetaDeltaFVarIds_2485_ = lean_ctor_get(v___x_2483_, 2);
v_postponed_2486_ = lean_ctor_get(v___x_2483_, 3);
v_diag_2487_ = lean_ctor_get(v___x_2483_, 4);
v_isSharedCheck_2532_ = !lean_is_exclusive(v___x_2483_);
if (v_isSharedCheck_2532_ == 0)
{
lean_object* v_unused_2533_; 
v_unused_2533_ = lean_ctor_get(v___x_2483_, 1);
lean_dec(v_unused_2533_);
v___x_2489_ = v___x_2483_;
v_isShared_2490_ = v_isSharedCheck_2532_;
goto v_resetjp_2488_;
}
else
{
lean_inc(v_diag_2487_);
lean_inc(v_postponed_2486_);
lean_inc(v_zetaDeltaFVarIds_2485_);
lean_inc(v_mctx_2484_);
lean_dec(v___x_2483_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2532_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
lean_object* v___x_2492_; 
if (v_isShared_2490_ == 0)
{
lean_ctor_set(v___x_2489_, 1, v___x_2434_);
v___x_2492_ = v___x_2489_;
goto v_reusejp_2491_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v_mctx_2484_);
lean_ctor_set(v_reuseFailAlloc_2531_, 1, v___x_2434_);
lean_ctor_set(v_reuseFailAlloc_2531_, 2, v_zetaDeltaFVarIds_2485_);
lean_ctor_set(v_reuseFailAlloc_2531_, 3, v_postponed_2486_);
lean_ctor_set(v_reuseFailAlloc_2531_, 4, v_diag_2487_);
v___x_2492_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2491_;
}
v_reusejp_2491_:
{
lean_object* v___x_2493_; lean_object* v___x_2494_; lean_object* v_env_2495_; lean_object* v_nextMacroScope_2496_; lean_object* v_ngen_2497_; lean_object* v_auxDeclNGen_2498_; lean_object* v_traceState_2499_; lean_object* v_recordedDeps_2500_; lean_object* v_messages_2501_; lean_object* v_infoState_2502_; lean_object* v_snapshotTasks_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2529_; 
v___x_2493_ = lean_st_ref_put(v_a_2374_, v___x_2492_);
v___x_2494_ = lean_st_ref_take(v_a_2376_);
v_env_2495_ = lean_ctor_get(v___x_2494_, 0);
v_nextMacroScope_2496_ = lean_ctor_get(v___x_2494_, 1);
v_ngen_2497_ = lean_ctor_get(v___x_2494_, 2);
v_auxDeclNGen_2498_ = lean_ctor_get(v___x_2494_, 3);
v_traceState_2499_ = lean_ctor_get(v___x_2494_, 4);
v_recordedDeps_2500_ = lean_ctor_get(v___x_2494_, 6);
v_messages_2501_ = lean_ctor_get(v___x_2494_, 7);
v_infoState_2502_ = lean_ctor_get(v___x_2494_, 8);
v_snapshotTasks_2503_ = lean_ctor_get(v___x_2494_, 9);
v_isSharedCheck_2529_ = !lean_is_exclusive(v___x_2494_);
if (v_isSharedCheck_2529_ == 0)
{
lean_object* v_unused_2530_; 
v_unused_2530_ = lean_ctor_get(v___x_2494_, 5);
lean_dec(v_unused_2530_);
v___x_2505_ = v___x_2494_;
v_isShared_2506_ = v_isSharedCheck_2529_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_snapshotTasks_2503_);
lean_inc(v_infoState_2502_);
lean_inc(v_messages_2501_);
lean_inc(v_recordedDeps_2500_);
lean_inc(v_traceState_2499_);
lean_inc(v_auxDeclNGen_2498_);
lean_inc(v_ngen_2497_);
lean_inc(v_nextMacroScope_2496_);
lean_inc(v_env_2495_);
lean_dec(v___x_2494_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2529_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v___x_2507_; lean_object* v___x_2509_; 
lean_inc(v_declName_2371_);
v___x_2507_ = l_Lean_addProtected(v_env_2495_, v_declName_2371_);
if (v_isShared_2506_ == 0)
{
lean_ctor_set(v___x_2505_, 5, v___x_2422_);
lean_ctor_set(v___x_2505_, 0, v___x_2507_);
v___x_2509_ = v___x_2505_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2507_);
lean_ctor_set(v_reuseFailAlloc_2528_, 1, v_nextMacroScope_2496_);
lean_ctor_set(v_reuseFailAlloc_2528_, 2, v_ngen_2497_);
lean_ctor_set(v_reuseFailAlloc_2528_, 3, v_auxDeclNGen_2498_);
lean_ctor_set(v_reuseFailAlloc_2528_, 4, v_traceState_2499_);
lean_ctor_set(v_reuseFailAlloc_2528_, 5, v___x_2422_);
lean_ctor_set(v_reuseFailAlloc_2528_, 6, v_recordedDeps_2500_);
lean_ctor_set(v_reuseFailAlloc_2528_, 7, v_messages_2501_);
lean_ctor_set(v_reuseFailAlloc_2528_, 8, v_infoState_2502_);
lean_ctor_set(v_reuseFailAlloc_2528_, 9, v_snapshotTasks_2503_);
v___x_2509_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v_mctx_2512_; lean_object* v_zetaDeltaFVarIds_2513_; lean_object* v_postponed_2514_; lean_object* v_diag_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2526_; 
v___x_2510_ = lean_st_ref_put(v_a_2376_, v___x_2509_);
v___x_2511_ = lean_st_ref_take(v_a_2374_);
v_mctx_2512_ = lean_ctor_get(v___x_2511_, 0);
v_zetaDeltaFVarIds_2513_ = lean_ctor_get(v___x_2511_, 2);
v_postponed_2514_ = lean_ctor_get(v___x_2511_, 3);
v_diag_2515_ = lean_ctor_get(v___x_2511_, 4);
v_isSharedCheck_2526_ = !lean_is_exclusive(v___x_2511_);
if (v_isSharedCheck_2526_ == 0)
{
lean_object* v_unused_2527_; 
v_unused_2527_ = lean_ctor_get(v___x_2511_, 1);
lean_dec(v_unused_2527_);
v___x_2517_ = v___x_2511_;
v_isShared_2518_ = v_isSharedCheck_2526_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_diag_2515_);
lean_inc(v_postponed_2514_);
lean_inc(v_zetaDeltaFVarIds_2513_);
lean_inc(v_mctx_2512_);
lean_dec(v___x_2511_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2526_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v___x_2520_; 
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 1, v___x_2434_);
v___x_2520_ = v___x_2517_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2525_; 
v_reuseFailAlloc_2525_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2525_, 0, v_mctx_2512_);
lean_ctor_set(v_reuseFailAlloc_2525_, 1, v___x_2434_);
lean_ctor_set(v_reuseFailAlloc_2525_, 2, v_zetaDeltaFVarIds_2513_);
lean_ctor_set(v_reuseFailAlloc_2525_, 3, v_postponed_2514_);
lean_ctor_set(v_reuseFailAlloc_2525_, 4, v_diag_2515_);
v___x_2520_ = v_reuseFailAlloc_2525_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; 
v___x_2521_ = lean_st_ref_put(v_a_2374_, v___x_2520_);
v___x_2522_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v_declName_2371_);
v___x_2523_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v___x_2522_, v_declName_2371_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
if (lean_ptr_tag(v___x_2523_) == 0)
{
lean_object* v___x_2524_; 
lean_dec_ref_known(v___x_2523_, 1);
v___x_2524_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(v_declName_2371_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
return v___x_2524_;
}
else
{
lean_dec(v_declName_2371_);
return v___x_2523_;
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
lean_dec(v_declName_2371_);
return v___x_2407_;
}
}
}
else
{
lean_object* v_a_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2558_; 
lean_dec(v_levelParams_2388_);
lean_dec(v_declName_2371_);
v_a_2551_ = lean_ctor_get(v___x_2401_, 0);
v_isSharedCheck_2558_ = !lean_is_exclusive(v___x_2401_);
if (v_isSharedCheck_2558_ == 0)
{
v___x_2553_ = v___x_2401_;
v_isShared_2554_ = v_isSharedCheck_2558_;
goto v_resetjp_2552_;
}
else
{
lean_inc(v_a_2551_);
lean_dec(v___x_2401_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2558_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2556_; 
if (v_isShared_2554_ == 0)
{
v___x_2556_ = v___x_2553_;
goto v_reusejp_2555_;
}
else
{
lean_object* v_reuseFailAlloc_2557_; 
v_reuseFailAlloc_2557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2557_, 0, v_a_2551_);
v___x_2556_ = v_reuseFailAlloc_2557_;
goto v_reusejp_2555_;
}
v_reusejp_2555_:
{
return v___x_2556_;
}
}
}
}
}
else
{
lean_object* v___x_2560_; lean_object* v___x_2561_; 
lean_dec(v___x_2391_);
lean_dec_ref(v_type_2389_);
lean_dec(v_levelParams_2388_);
lean_dec(v_name_2387_);
lean_dec(v___x_2384_);
lean_del_object(v___x_2382_);
lean_dec_ref(v_val_2380_);
lean_dec(v_indName_2372_);
lean_dec(v_declName_2371_);
v___x_2560_ = lean_obj_once(&l_Lean_mkCasesOnSameCtorHet___closed__3, &l_Lean_mkCasesOnSameCtorHet___closed__3_once, _init_l_Lean_mkCasesOnSameCtorHet___closed__3);
v___x_2561_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_2560_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
return v___x_2561_;
}
}
else
{
lean_object* v_a_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2569_; 
lean_dec(v___x_2384_);
lean_del_object(v___x_2382_);
lean_dec_ref(v_val_2380_);
lean_dec(v_indName_2372_);
lean_dec(v_declName_2371_);
v_a_2562_ = lean_ctor_get(v___x_2385_, 0);
v_isSharedCheck_2569_ = !lean_is_exclusive(v___x_2385_);
if (v_isSharedCheck_2569_ == 0)
{
v___x_2564_ = v___x_2385_;
v_isShared_2565_ = v_isSharedCheck_2569_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_a_2562_);
lean_dec(v___x_2385_);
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
lean_object* v___x_2571_; lean_object* v___x_2572_; 
lean_dec(v_a_2379_);
lean_dec(v_indName_2372_);
lean_dec(v_declName_2371_);
v___x_2571_ = lean_obj_once(&l_Lean_mkCasesOnSameCtorHet___closed__5, &l_Lean_mkCasesOnSameCtorHet___closed__5_once, _init_l_Lean_mkCasesOnSameCtorHet___closed__5);
v___x_2572_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_2571_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_);
return v___x_2572_;
}
}
else
{
lean_object* v_a_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2580_; 
lean_dec(v_indName_2372_);
lean_dec(v_declName_2371_);
v_a_2573_ = lean_ctor_get(v___x_2378_, 0);
v_isSharedCheck_2580_ = !lean_is_exclusive(v___x_2378_);
if (v_isSharedCheck_2580_ == 0)
{
v___x_2575_ = v___x_2378_;
v_isShared_2576_ = v_isSharedCheck_2580_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_a_2573_);
lean_dec(v___x_2378_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2580_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v___x_2578_; 
if (v_isShared_2576_ == 0)
{
v___x_2578_ = v___x_2575_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v_a_2573_);
v___x_2578_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
return v___x_2578_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___boxed(lean_object* v_declName_2581_, lean_object* v_indName_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_){
_start:
{
lean_object* v_res_2588_; 
v_res_2588_ = l_Lean_mkCasesOnSameCtorHet(v_declName_2581_, v_indName_2582_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_);
lean_dec(v_a_2586_);
lean_dec_ref(v_a_2585_);
lean_dec(v_a_2584_);
lean_dec_ref(v_a_2583_);
return v_res_2588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4(lean_object* v_00_u03b1_2589_, lean_object* v_name_2590_, lean_object* v_type_2591_, lean_object* v_k_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_){
_start:
{
lean_object* v___x_2598_; 
v___x_2598_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_name_2590_, v_type_2591_, v_k_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_);
return v___x_2598_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___boxed(lean_object* v_00_u03b1_2599_, lean_object* v_name_2600_, lean_object* v_type_2601_, lean_object* v_k_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_){
_start:
{
lean_object* v_res_2608_; 
v_res_2608_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4(v_00_u03b1_2599_, v_name_2600_, v_type_2601_, v_k_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_);
lean_dec(v___y_2606_);
lean_dec_ref(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2603_);
return v_res_2608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5(lean_object* v_tail_2609_, lean_object* v_params_2610_, lean_object* v_alts_2611_, lean_object* v___x_2612_, lean_object* v_ism2_2613_, lean_object* v_motive_2614_, lean_object* v_val_2615_, lean_object* v_indName_2616_, lean_object* v___x_2617_, lean_object* v___x_2618_, lean_object* v___x_2619_, lean_object* v_as_2620_, size_t v_sz_2621_, size_t v_i_2622_, lean_object* v_bs_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_){
_start:
{
lean_object* v___x_2629_; 
v___x_2629_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_2609_, v_params_2610_, v_alts_2611_, v___x_2612_, v_ism2_2613_, v_motive_2614_, v_val_2615_, v_indName_2616_, v___x_2617_, v___x_2618_, v___x_2619_, v_sz_2621_, v_i_2622_, v_bs_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
return v___x_2629_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___boxed(lean_object** _args){
lean_object* v_tail_2630_ = _args[0];
lean_object* v_params_2631_ = _args[1];
lean_object* v_alts_2632_ = _args[2];
lean_object* v___x_2633_ = _args[3];
lean_object* v_ism2_2634_ = _args[4];
lean_object* v_motive_2635_ = _args[5];
lean_object* v_val_2636_ = _args[6];
lean_object* v_indName_2637_ = _args[7];
lean_object* v___x_2638_ = _args[8];
lean_object* v___x_2639_ = _args[9];
lean_object* v___x_2640_ = _args[10];
lean_object* v_as_2641_ = _args[11];
lean_object* v_sz_2642_ = _args[12];
lean_object* v_i_2643_ = _args[13];
lean_object* v_bs_2644_ = _args[14];
lean_object* v___y_2645_ = _args[15];
lean_object* v___y_2646_ = _args[16];
lean_object* v___y_2647_ = _args[17];
lean_object* v___y_2648_ = _args[18];
lean_object* v___y_2649_ = _args[19];
_start:
{
size_t v_sz_boxed_2650_; size_t v_i_boxed_2651_; lean_object* v_res_2652_; 
v_sz_boxed_2650_ = lean_unbox_usize(v_sz_2642_);
lean_dec(v_sz_2642_);
v_i_boxed_2651_ = lean_unbox_usize(v_i_2643_);
lean_dec(v_i_2643_);
v_res_2652_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5(v_tail_2630_, v_params_2631_, v_alts_2632_, v___x_2633_, v_ism2_2634_, v_motive_2635_, v_val_2636_, v_indName_2637_, v___x_2638_, v___x_2639_, v___x_2640_, v_as_2641_, v_sz_boxed_2650_, v_i_boxed_2651_, v_bs_2644_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_);
lean_dec(v___y_2648_);
lean_dec_ref(v___y_2647_);
lean_dec(v___y_2646_);
lean_dec_ref(v___y_2645_);
lean_dec_ref(v_as_2641_);
return v_res_2652_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(lean_object* v_tail_2653_, lean_object* v_params_2654_, lean_object* v___x_2655_, lean_object* v_motive_2656_, lean_object* v_as_2657_, size_t v_sz_2658_, size_t v_i_2659_, lean_object* v_bs_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_){
_start:
{
lean_object* v___x_2666_; 
v___x_2666_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_2653_, v_params_2654_, v___x_2655_, v_motive_2656_, v_sz_2658_, v_i_2659_, v_bs_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_);
return v___x_2666_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___boxed(lean_object* v_tail_2667_, lean_object* v_params_2668_, lean_object* v___x_2669_, lean_object* v_motive_2670_, lean_object* v_as_2671_, lean_object* v_sz_2672_, lean_object* v_i_2673_, lean_object* v_bs_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_){
_start:
{
size_t v_sz_boxed_2680_; size_t v_i_boxed_2681_; lean_object* v_res_2682_; 
v_sz_boxed_2680_ = lean_unbox_usize(v_sz_2672_);
lean_dec(v_sz_2672_);
v_i_boxed_2681_ = lean_unbox_usize(v_i_2673_);
lean_dec(v_i_2673_);
v_res_2682_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(v_tail_2667_, v_params_2668_, v___x_2669_, v_motive_2670_, v_as_2671_, v_sz_boxed_2680_, v_i_boxed_2681_, v_bs_2674_, v___y_2675_, v___y_2676_, v___y_2677_, v___y_2678_);
lean_dec(v___y_2678_);
lean_dec_ref(v___y_2677_);
lean_dec(v___y_2676_);
lean_dec_ref(v___y_2675_);
lean_dec_ref(v_as_2671_);
lean_dec_ref(v_params_2668_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11(lean_object* v_00_u03b1_2683_, lean_object* v_x_2684_, uint8_t v_isExporting_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_){
_start:
{
lean_object* v___x_2691_; 
v___x_2691_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_x_2684_, v_isExporting_2685_, v___y_2686_, v___y_2687_, v___y_2688_, v___y_2689_);
return v___x_2691_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___boxed(lean_object* v_00_u03b1_2692_, lean_object* v_x_2693_, lean_object* v_isExporting_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
uint8_t v_isExporting_boxed_2700_; lean_object* v_res_2701_; 
v_isExporting_boxed_2700_ = lean_unbox(v_isExporting_2694_);
v_res_2701_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11(v_00_u03b1_2692_, v_x_2693_, v_isExporting_boxed_2700_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_);
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
return v_res_2701_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15(lean_object* v_00_u03b2_2702_){
_start:
{
lean_object* v___x_2703_; 
v___x_2703_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2703_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(){
_start:
{
lean_object* v___x_2705_; 
v___x_2705_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2705_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___boxed(lean_object* v___dummy_2706_){
_start:
{
lean_object* v_res_2707_; 
v_res_2707_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg();
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12(lean_object* v_00_u03b2_2708_){
_start:
{
lean_object* v___x_2709_; 
v___x_2709_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2709_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(lean_object* v_00_u03b1_2710_, lean_object* v_constName_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_){
_start:
{
lean_object* v___x_2717_; 
v___x_2717_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
return v___x_2717_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2718_, lean_object* v_constName_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
lean_object* v_res_2725_; 
v_res_2725_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(v_00_u03b1_2718_, v_constName_2719_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
lean_dec(v___y_2723_);
lean_dec_ref(v___y_2722_);
lean_dec(v___y_2721_);
lean_dec_ref(v___y_2720_);
return v_res_2725_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(lean_object* v_00_u03b1_2726_, lean_object* v_attrName_2727_, lean_object* v_declName_2728_, lean_object* v_asyncPrefix_x3f_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_){
_start:
{
lean_object* v___x_2735_; 
v___x_2735_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_attrName_2727_, v_declName_2728_, v_asyncPrefix_x3f_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_);
return v___x_2735_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___boxed(lean_object* v_00_u03b1_2736_, lean_object* v_attrName_2737_, lean_object* v_declName_2738_, lean_object* v_asyncPrefix_x3f_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_, lean_object* v___y_2744_){
_start:
{
lean_object* v_res_2745_; 
v_res_2745_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(v_00_u03b1_2736_, v_attrName_2737_, v_declName_2738_, v_asyncPrefix_x3f_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_);
lean_dec(v___y_2743_);
lean_dec_ref(v___y_2742_);
lean_dec(v___y_2741_);
lean_dec_ref(v___y_2740_);
return v_res_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(lean_object* v_00_u03b1_2746_, lean_object* v_attrName_2747_, lean_object* v_declName_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_){
_start:
{
lean_object* v___x_2754_; 
v___x_2754_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_attrName_2747_, v_declName_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_);
return v___x_2754_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___boxed(lean_object* v_00_u03b1_2755_, lean_object* v_attrName_2756_, lean_object* v_declName_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_){
_start:
{
lean_object* v_res_2763_; 
v_res_2763_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(v_00_u03b1_2755_, v_attrName_2756_, v_declName_2757_, v___y_2758_, v___y_2759_, v___y_2760_, v___y_2761_);
lean_dec(v___y_2761_);
lean_dec_ref(v___y_2760_);
lean_dec(v___y_2759_);
lean_dec_ref(v___y_2758_);
return v_res_2763_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(lean_object* v_declName_2764_, uint8_t v_s_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_){
_start:
{
lean_object* v___x_2771_; 
v___x_2771_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2764_, v_s_2765_, v___y_2767_, v___y_2769_);
return v___x_2771_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___boxed(lean_object* v_declName_2772_, lean_object* v_s_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_){
_start:
{
uint8_t v_s_boxed_2779_; lean_object* v_res_2780_; 
v_s_boxed_2779_ = lean_unbox(v_s_2773_);
v_res_2780_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(v_declName_2772_, v_s_boxed_2779_, v___y_2774_, v___y_2775_, v___y_2776_, v___y_2777_);
lean_dec(v___y_2777_);
lean_dec_ref(v___y_2776_);
lean_dec(v___y_2775_);
lean_dec_ref(v___y_2774_);
return v_res_2780_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7(lean_object* v_00_u03b1_2781_, lean_object* v_ref_2782_, lean_object* v_constName_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_){
_start:
{
lean_object* v___x_2789_; 
v___x_2789_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_2782_, v_constName_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_);
return v___x_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___boxed(lean_object* v_00_u03b1_2790_, lean_object* v_ref_2791_, lean_object* v_constName_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_){
_start:
{
lean_object* v_res_2798_; 
v_res_2798_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7(v_00_u03b1_2790_, v_ref_2791_, v_constName_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_);
lean_dec(v___y_2796_);
lean_dec_ref(v___y_2795_);
lean_dec(v___y_2794_);
lean_dec_ref(v___y_2793_);
lean_dec(v_ref_2791_);
return v_res_2798_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23(lean_object* v_00_u03b1_2799_, lean_object* v_msg_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_){
_start:
{
lean_object* v___x_2806_; 
v___x_2806_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_);
return v___x_2806_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___boxed(lean_object* v_00_u03b1_2807_, lean_object* v_msg_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_){
_start:
{
lean_object* v_res_2814_; 
v_res_2814_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23(v_00_u03b1_2807_, v_msg_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_);
lean_dec(v___y_2812_);
lean_dec_ref(v___y_2811_);
lean_dec(v___y_2810_);
lean_dec_ref(v___y_2809_);
return v_res_2814_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19(lean_object* v_00_u03b1_2815_, lean_object* v_ref_2816_, lean_object* v_msg_2817_, lean_object* v_declHint_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_){
_start:
{
lean_object* v___x_2824_; 
v___x_2824_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_2816_, v_msg_2817_, v_declHint_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_);
return v___x_2824_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___boxed(lean_object* v_00_u03b1_2825_, lean_object* v_ref_2826_, lean_object* v_msg_2827_, lean_object* v_declHint_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_){
_start:
{
lean_object* v_res_2834_; 
v_res_2834_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19(v_00_u03b1_2825_, v_ref_2826_, v_msg_2827_, v_declHint_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_);
lean_dec(v___y_2832_);
lean_dec_ref(v___y_2831_);
lean_dec(v___y_2830_);
lean_dec_ref(v___y_2829_);
lean_dec(v_ref_2826_);
return v_res_2834_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30(lean_object* v_msg_2835_, lean_object* v_declHint_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_){
_start:
{
lean_object* v___x_2842_; 
v___x_2842_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_2835_, v_declHint_2836_, v___y_2840_);
return v___x_2842_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___boxed(lean_object* v_msg_2843_, lean_object* v_declHint_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_){
_start:
{
lean_object* v_res_2850_; 
v_res_2850_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30(v_msg_2843_, v_declHint_2844_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_);
lean_dec(v___y_2848_);
lean_dec_ref(v___y_2847_);
lean_dec(v___y_2846_);
lean_dec_ref(v___y_2845_);
return v_res_2850_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26(lean_object* v_00_u03b1_2851_, lean_object* v_ref_2852_, lean_object* v_msg_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_){
_start:
{
lean_object* v___x_2859_; 
v___x_2859_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_2852_, v_msg_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_);
return v___x_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___boxed(lean_object* v_00_u03b1_2860_, lean_object* v_ref_2861_, lean_object* v_msg_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_){
_start:
{
lean_object* v_res_2868_; 
v_res_2868_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26(v_00_u03b1_2860_, v_ref_2861_, v_msg_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_);
lean_dec(v___y_2866_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec_ref(v___y_2863_);
lean_dec(v_ref_2861_);
return v_res_2868_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(lean_object* v_e_2869_, lean_object* v___y_2870_){
_start:
{
uint8_t v___x_2872_; 
v___x_2872_ = l_Lean_Expr_hasMVar(v_e_2869_);
if (v___x_2872_ == 0)
{
lean_object* v___x_2873_; 
v___x_2873_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2873_, 0, v_e_2869_);
return v___x_2873_;
}
else
{
lean_object* v___x_2874_; lean_object* v_mctx_2875_; lean_object* v___x_2876_; lean_object* v_fst_2877_; lean_object* v_snd_2878_; lean_object* v___x_2879_; lean_object* v_cache_2880_; lean_object* v_zetaDeltaFVarIds_2881_; lean_object* v_postponed_2882_; lean_object* v_diag_2883_; lean_object* v___x_2885_; uint8_t v_isShared_2886_; uint8_t v_isSharedCheck_2892_; 
v___x_2874_ = lean_st_ref_get(v___y_2870_);
v_mctx_2875_ = lean_ctor_get(v___x_2874_, 0);
lean_inc_ref(v_mctx_2875_);
lean_dec(v___x_2874_);
v___x_2876_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2869_, v_mctx_2875_);
v_fst_2877_ = lean_ctor_get(v___x_2876_, 0);
lean_inc(v_fst_2877_);
v_snd_2878_ = lean_ctor_get(v___x_2876_, 1);
lean_inc(v_snd_2878_);
lean_dec_ref(v___x_2876_);
v___x_2879_ = lean_st_ref_take(v___y_2870_);
v_cache_2880_ = lean_ctor_get(v___x_2879_, 1);
v_zetaDeltaFVarIds_2881_ = lean_ctor_get(v___x_2879_, 2);
v_postponed_2882_ = lean_ctor_get(v___x_2879_, 3);
v_diag_2883_ = lean_ctor_get(v___x_2879_, 4);
v_isSharedCheck_2892_ = !lean_is_exclusive(v___x_2879_);
if (v_isSharedCheck_2892_ == 0)
{
lean_object* v_unused_2893_; 
v_unused_2893_ = lean_ctor_get(v___x_2879_, 0);
lean_dec(v_unused_2893_);
v___x_2885_ = v___x_2879_;
v_isShared_2886_ = v_isSharedCheck_2892_;
goto v_resetjp_2884_;
}
else
{
lean_inc(v_diag_2883_);
lean_inc(v_postponed_2882_);
lean_inc(v_zetaDeltaFVarIds_2881_);
lean_inc(v_cache_2880_);
lean_dec(v___x_2879_);
v___x_2885_ = lean_box(0);
v_isShared_2886_ = v_isSharedCheck_2892_;
goto v_resetjp_2884_;
}
v_resetjp_2884_:
{
lean_object* v___x_2888_; 
if (v_isShared_2886_ == 0)
{
lean_ctor_set(v___x_2885_, 0, v_snd_2878_);
v___x_2888_ = v___x_2885_;
goto v_reusejp_2887_;
}
else
{
lean_object* v_reuseFailAlloc_2891_; 
v_reuseFailAlloc_2891_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2891_, 0, v_snd_2878_);
lean_ctor_set(v_reuseFailAlloc_2891_, 1, v_cache_2880_);
lean_ctor_set(v_reuseFailAlloc_2891_, 2, v_zetaDeltaFVarIds_2881_);
lean_ctor_set(v_reuseFailAlloc_2891_, 3, v_postponed_2882_);
lean_ctor_set(v_reuseFailAlloc_2891_, 4, v_diag_2883_);
v___x_2888_ = v_reuseFailAlloc_2891_;
goto v_reusejp_2887_;
}
v_reusejp_2887_:
{
lean_object* v___x_2889_; lean_object* v___x_2890_; 
v___x_2889_ = lean_st_ref_put(v___y_2870_, v___x_2888_);
v___x_2890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2890_, 0, v_fst_2877_);
return v___x_2890_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg___boxed(lean_object* v_e_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_){
_start:
{
lean_object* v_res_2897_; 
v_res_2897_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_e_2894_, v___y_2895_);
lean_dec(v___y_2895_);
return v_res_2897_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(lean_object* v_e_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_){
_start:
{
lean_object* v___x_2904_; 
v___x_2904_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_e_2898_, v___y_2900_);
return v___x_2904_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___boxed(lean_object* v_e_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_){
_start:
{
lean_object* v_res_2911_; 
v_res_2911_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(v_e_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_);
lean_dec(v___y_2909_);
lean_dec_ref(v___y_2908_);
lean_dec(v___y_2907_);
lean_dec_ref(v___y_2906_);
return v_res_2911_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0(lean_object* v_motive_2912_, lean_object* v___x_2913_, lean_object* v_newEqs1_2914_, uint8_t v___x_2915_, uint8_t v___x_2916_, uint8_t v___x_2917_, lean_object* v_ism1_x27_2918_, lean_object* v_ism2_x27_2919_, lean_object* v_newRefls1_2920_, lean_object* v_newEqs2_2921_, lean_object* v_newRefls2_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_){
_start:
{
lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; 
v___x_2928_ = l_Lean_mkAppN(v_motive_2912_, v___x_2913_);
v___x_2929_ = l_Array_append___redArg(v_newEqs1_2914_, v_newEqs2_2921_);
v___x_2930_ = l_Lean_Meta_mkForallFVars(v___x_2929_, v___x_2928_, v___x_2915_, v___x_2916_, v___x_2916_, v___x_2917_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_);
lean_dec_ref(v___x_2929_);
if (lean_ptr_tag(v___x_2930_) == 0)
{
lean_object* v_a_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; 
v_a_2931_ = lean_ctor_get(v___x_2930_, 0);
lean_inc(v_a_2931_);
lean_dec_ref_known(v___x_2930_, 1);
v___x_2932_ = l_Array_append___redArg(v_ism1_x27_2918_, v_ism2_x27_2919_);
v___x_2933_ = l_Lean_Meta_mkLambdaFVars(v___x_2932_, v_a_2931_, v___x_2915_, v___x_2916_, v___x_2915_, v___x_2916_, v___x_2917_, v___y_2923_, v___y_2924_, v___y_2925_, v___y_2926_);
lean_dec_ref(v___x_2932_);
if (lean_ptr_tag(v___x_2933_) == 0)
{
lean_object* v_a_2934_; lean_object* v___x_2936_; uint8_t v_isShared_2937_; uint8_t v_isSharedCheck_2943_; 
v_a_2934_ = lean_ctor_get(v___x_2933_, 0);
v_isSharedCheck_2943_ = !lean_is_exclusive(v___x_2933_);
if (v_isSharedCheck_2943_ == 0)
{
v___x_2936_ = v___x_2933_;
v_isShared_2937_ = v_isSharedCheck_2943_;
goto v_resetjp_2935_;
}
else
{
lean_inc(v_a_2934_);
lean_dec(v___x_2933_);
v___x_2936_ = lean_box(0);
v_isShared_2937_ = v_isSharedCheck_2943_;
goto v_resetjp_2935_;
}
v_resetjp_2935_:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2941_; 
v___x_2938_ = l_Array_append___redArg(v_newRefls1_2920_, v_newRefls2_2922_);
v___x_2939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2939_, 0, v_a_2934_);
lean_ctor_set(v___x_2939_, 1, v___x_2938_);
if (v_isShared_2937_ == 0)
{
lean_ctor_set(v___x_2936_, 0, v___x_2939_);
v___x_2941_ = v___x_2936_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2942_; 
v_reuseFailAlloc_2942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2942_, 0, v___x_2939_);
v___x_2941_ = v_reuseFailAlloc_2942_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
return v___x_2941_;
}
}
}
else
{
lean_object* v_a_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2951_; 
lean_dec_ref(v_newRefls1_2920_);
v_a_2944_ = lean_ctor_get(v___x_2933_, 0);
v_isSharedCheck_2951_ = !lean_is_exclusive(v___x_2933_);
if (v_isSharedCheck_2951_ == 0)
{
v___x_2946_ = v___x_2933_;
v_isShared_2947_ = v_isSharedCheck_2951_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_a_2944_);
lean_dec(v___x_2933_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2951_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v___x_2949_; 
if (v_isShared_2947_ == 0)
{
v___x_2949_ = v___x_2946_;
goto v_reusejp_2948_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v_a_2944_);
v___x_2949_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2948_;
}
v_reusejp_2948_:
{
return v___x_2949_;
}
}
}
}
else
{
lean_object* v_a_2952_; lean_object* v___x_2954_; uint8_t v_isShared_2955_; uint8_t v_isSharedCheck_2959_; 
lean_dec_ref(v_newRefls1_2920_);
lean_dec_ref(v_ism1_x27_2918_);
v_a_2952_ = lean_ctor_get(v___x_2930_, 0);
v_isSharedCheck_2959_ = !lean_is_exclusive(v___x_2930_);
if (v_isSharedCheck_2959_ == 0)
{
v___x_2954_ = v___x_2930_;
v_isShared_2955_ = v_isSharedCheck_2959_;
goto v_resetjp_2953_;
}
else
{
lean_inc(v_a_2952_);
lean_dec(v___x_2930_);
v___x_2954_ = lean_box(0);
v_isShared_2955_ = v_isSharedCheck_2959_;
goto v_resetjp_2953_;
}
v_resetjp_2953_:
{
lean_object* v___x_2957_; 
if (v_isShared_2955_ == 0)
{
v___x_2957_ = v___x_2954_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v_a_2952_);
v___x_2957_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
return v___x_2957_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0___boxed(lean_object* v_motive_2960_, lean_object* v___x_2961_, lean_object* v_newEqs1_2962_, lean_object* v___x_2963_, lean_object* v___x_2964_, lean_object* v___x_2965_, lean_object* v_ism1_x27_2966_, lean_object* v_ism2_x27_2967_, lean_object* v_newRefls1_2968_, lean_object* v_newEqs2_2969_, lean_object* v_newRefls2_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_){
_start:
{
uint8_t v___x_14247__boxed_2976_; uint8_t v___x_14248__boxed_2977_; uint8_t v___x_14249__boxed_2978_; lean_object* v_res_2979_; 
v___x_14247__boxed_2976_ = lean_unbox(v___x_2963_);
v___x_14248__boxed_2977_ = lean_unbox(v___x_2964_);
v___x_14249__boxed_2978_ = lean_unbox(v___x_2965_);
v_res_2979_ = l_Lean_mkCasesOnSameCtor___lam__0(v_motive_2960_, v___x_2961_, v_newEqs1_2962_, v___x_14247__boxed_2976_, v___x_14248__boxed_2977_, v___x_14249__boxed_2978_, v_ism1_x27_2966_, v_ism2_x27_2967_, v_newRefls1_2968_, v_newEqs2_2969_, v_newRefls2_2970_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_);
lean_dec(v___y_2974_);
lean_dec_ref(v___y_2973_);
lean_dec(v___y_2972_);
lean_dec_ref(v___y_2971_);
lean_dec_ref(v_newRefls2_2970_);
lean_dec_ref(v_newEqs2_2969_);
lean_dec_ref(v_ism2_x27_2967_);
lean_dec_ref(v___x_2961_);
return v_res_2979_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1(lean_object* v_motive_2980_, lean_object* v___x_2981_, uint8_t v___x_2982_, uint8_t v___x_2983_, uint8_t v___x_2984_, lean_object* v_ism1_x27_2985_, lean_object* v_ism2_x27_2986_, lean_object* v_is_2987_, lean_object* v___x_2988_, lean_object* v_newEqs1_2989_, lean_object* v_newRefls1_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___f_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; 
v___x_2996_ = lean_box(v___x_2982_);
v___x_2997_ = lean_box(v___x_2983_);
v___x_2998_ = lean_box(v___x_2984_);
lean_inc_ref(v_ism2_x27_2986_);
v___f_2999_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__0___boxed), 16, 9);
lean_closure_set(v___f_2999_, 0, v_motive_2980_);
lean_closure_set(v___f_2999_, 1, v___x_2981_);
lean_closure_set(v___f_2999_, 2, v_newEqs1_2989_);
lean_closure_set(v___f_2999_, 3, v___x_2996_);
lean_closure_set(v___f_2999_, 4, v___x_2997_);
lean_closure_set(v___f_2999_, 5, v___x_2998_);
lean_closure_set(v___f_2999_, 6, v_ism1_x27_2985_);
lean_closure_set(v___f_2999_, 7, v_ism2_x27_2986_);
lean_closure_set(v___f_2999_, 8, v_newRefls1_2990_);
v___x_3000_ = lean_array_push(v_is_2987_, v___x_2988_);
v___x_3001_ = l_Lean_Meta_withNewEqs___redArg(v___x_3000_, v_ism2_x27_2986_, v___f_2999_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_);
return v___x_3001_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1___boxed(lean_object* v_motive_3002_, lean_object* v___x_3003_, lean_object* v___x_3004_, lean_object* v___x_3005_, lean_object* v___x_3006_, lean_object* v_ism1_x27_3007_, lean_object* v_ism2_x27_3008_, lean_object* v_is_3009_, lean_object* v___x_3010_, lean_object* v_newEqs1_3011_, lean_object* v_newRefls1_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_){
_start:
{
uint8_t v___x_14338__boxed_3018_; uint8_t v___x_14339__boxed_3019_; uint8_t v___x_14340__boxed_3020_; lean_object* v_res_3021_; 
v___x_14338__boxed_3018_ = lean_unbox(v___x_3004_);
v___x_14339__boxed_3019_ = lean_unbox(v___x_3005_);
v___x_14340__boxed_3020_ = lean_unbox(v___x_3006_);
v_res_3021_ = l_Lean_mkCasesOnSameCtor___lam__1(v_motive_3002_, v___x_3003_, v___x_14338__boxed_3018_, v___x_14339__boxed_3019_, v___x_14340__boxed_3020_, v_ism1_x27_3007_, v_ism2_x27_3008_, v_is_3009_, v___x_3010_, v_newEqs1_3011_, v_newRefls1_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_);
lean_dec(v___y_3016_);
lean_dec_ref(v___y_3015_);
lean_dec(v___y_3014_);
lean_dec_ref(v___y_3013_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2(lean_object* v___x_3022_, uint8_t v___x_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_){
_start:
{
lean_object* v___x_3029_; 
v___x_3029_ = l_Lean_addDecl(v___x_3022_, v___x_3023_, v___y_3026_, v___y_3027_);
return v___x_3029_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2___boxed(lean_object* v___x_3030_, lean_object* v___x_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_){
_start:
{
uint8_t v___x_14380__boxed_3037_; lean_object* v_res_3038_; 
v___x_14380__boxed_3037_ = lean_unbox(v___x_3031_);
v_res_3038_ = l_Lean_mkCasesOnSameCtor___lam__2(v___x_3030_, v___x_14380__boxed_3037_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_);
lean_dec(v___y_3035_);
lean_dec_ref(v___y_3034_);
lean_dec(v___y_3033_);
lean_dec_ref(v___y_3032_);
return v_res_3038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(lean_object* v_matcherName_3039_, lean_object* v_info_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_){
_start:
{
lean_object* v___x_3044_; lean_object* v_env_3045_; lean_object* v_nextMacroScope_3046_; lean_object* v_ngen_3047_; lean_object* v_auxDeclNGen_3048_; lean_object* v_traceState_3049_; lean_object* v_recordedDeps_3050_; lean_object* v_messages_3051_; lean_object* v_infoState_3052_; lean_object* v_snapshotTasks_3053_; lean_object* v___x_3055_; uint8_t v_isShared_3056_; uint8_t v_isSharedCheck_3080_; 
v___x_3044_ = lean_st_ref_take(v___y_3042_);
v_env_3045_ = lean_ctor_get(v___x_3044_, 0);
v_nextMacroScope_3046_ = lean_ctor_get(v___x_3044_, 1);
v_ngen_3047_ = lean_ctor_get(v___x_3044_, 2);
v_auxDeclNGen_3048_ = lean_ctor_get(v___x_3044_, 3);
v_traceState_3049_ = lean_ctor_get(v___x_3044_, 4);
v_recordedDeps_3050_ = lean_ctor_get(v___x_3044_, 6);
v_messages_3051_ = lean_ctor_get(v___x_3044_, 7);
v_infoState_3052_ = lean_ctor_get(v___x_3044_, 8);
v_snapshotTasks_3053_ = lean_ctor_get(v___x_3044_, 9);
v_isSharedCheck_3080_ = !lean_is_exclusive(v___x_3044_);
if (v_isSharedCheck_3080_ == 0)
{
lean_object* v_unused_3081_; 
v_unused_3081_ = lean_ctor_get(v___x_3044_, 5);
lean_dec(v_unused_3081_);
v___x_3055_ = v___x_3044_;
v_isShared_3056_ = v_isSharedCheck_3080_;
goto v_resetjp_3054_;
}
else
{
lean_inc(v_snapshotTasks_3053_);
lean_inc(v_infoState_3052_);
lean_inc(v_messages_3051_);
lean_inc(v_recordedDeps_3050_);
lean_inc(v_traceState_3049_);
lean_inc(v_auxDeclNGen_3048_);
lean_inc(v_ngen_3047_);
lean_inc(v_nextMacroScope_3046_);
lean_inc(v_env_3045_);
lean_dec(v___x_3044_);
v___x_3055_ = lean_box(0);
v_isShared_3056_ = v_isSharedCheck_3080_;
goto v_resetjp_3054_;
}
v_resetjp_3054_:
{
lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3060_; 
v___x_3057_ = l_Lean_Meta_Match_Extension_addMatcherInfo(v_env_3045_, v_matcherName_3039_, v_info_3040_);
v___x_3058_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_3056_ == 0)
{
lean_ctor_set(v___x_3055_, 5, v___x_3058_);
lean_ctor_set(v___x_3055_, 0, v___x_3057_);
v___x_3060_ = v___x_3055_;
goto v_reusejp_3059_;
}
else
{
lean_object* v_reuseFailAlloc_3079_; 
v_reuseFailAlloc_3079_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3079_, 0, v___x_3057_);
lean_ctor_set(v_reuseFailAlloc_3079_, 1, v_nextMacroScope_3046_);
lean_ctor_set(v_reuseFailAlloc_3079_, 2, v_ngen_3047_);
lean_ctor_set(v_reuseFailAlloc_3079_, 3, v_auxDeclNGen_3048_);
lean_ctor_set(v_reuseFailAlloc_3079_, 4, v_traceState_3049_);
lean_ctor_set(v_reuseFailAlloc_3079_, 5, v___x_3058_);
lean_ctor_set(v_reuseFailAlloc_3079_, 6, v_recordedDeps_3050_);
lean_ctor_set(v_reuseFailAlloc_3079_, 7, v_messages_3051_);
lean_ctor_set(v_reuseFailAlloc_3079_, 8, v_infoState_3052_);
lean_ctor_set(v_reuseFailAlloc_3079_, 9, v_snapshotTasks_3053_);
v___x_3060_ = v_reuseFailAlloc_3079_;
goto v_reusejp_3059_;
}
v_reusejp_3059_:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v_mctx_3063_; lean_object* v_zetaDeltaFVarIds_3064_; lean_object* v_postponed_3065_; lean_object* v_diag_3066_; lean_object* v___x_3068_; uint8_t v_isShared_3069_; uint8_t v_isSharedCheck_3077_; 
v___x_3061_ = lean_st_ref_put(v___y_3042_, v___x_3060_);
v___x_3062_ = lean_st_ref_take(v___y_3041_);
v_mctx_3063_ = lean_ctor_get(v___x_3062_, 0);
v_zetaDeltaFVarIds_3064_ = lean_ctor_get(v___x_3062_, 2);
v_postponed_3065_ = lean_ctor_get(v___x_3062_, 3);
v_diag_3066_ = lean_ctor_get(v___x_3062_, 4);
v_isSharedCheck_3077_ = !lean_is_exclusive(v___x_3062_);
if (v_isSharedCheck_3077_ == 0)
{
lean_object* v_unused_3078_; 
v_unused_3078_ = lean_ctor_get(v___x_3062_, 1);
lean_dec(v_unused_3078_);
v___x_3068_ = v___x_3062_;
v_isShared_3069_ = v_isSharedCheck_3077_;
goto v_resetjp_3067_;
}
else
{
lean_inc(v_diag_3066_);
lean_inc(v_postponed_3065_);
lean_inc(v_zetaDeltaFVarIds_3064_);
lean_inc(v_mctx_3063_);
lean_dec(v___x_3062_);
v___x_3068_ = lean_box(0);
v_isShared_3069_ = v_isSharedCheck_3077_;
goto v_resetjp_3067_;
}
v_resetjp_3067_:
{
lean_object* v___x_3070_; lean_object* v___x_3071_; lean_object* v___x_3073_; 
v___x_3070_ = lean_box(0);
v___x_3071_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_3069_ == 0)
{
lean_ctor_set(v___x_3068_, 1, v___x_3071_);
v___x_3073_ = v___x_3068_;
goto v_reusejp_3072_;
}
else
{
lean_object* v_reuseFailAlloc_3076_; 
v_reuseFailAlloc_3076_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3076_, 0, v_mctx_3063_);
lean_ctor_set(v_reuseFailAlloc_3076_, 1, v___x_3071_);
lean_ctor_set(v_reuseFailAlloc_3076_, 2, v_zetaDeltaFVarIds_3064_);
lean_ctor_set(v_reuseFailAlloc_3076_, 3, v_postponed_3065_);
lean_ctor_set(v_reuseFailAlloc_3076_, 4, v_diag_3066_);
v___x_3073_ = v_reuseFailAlloc_3076_;
goto v_reusejp_3072_;
}
v_reusejp_3072_:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; 
v___x_3074_ = lean_st_ref_put(v___y_3041_, v___x_3073_);
v___x_3075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3075_, 0, v___x_3070_);
return v___x_3075_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg___boxed(lean_object* v_matcherName_3082_, lean_object* v_info_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_){
_start:
{
lean_object* v_res_3087_; 
v_res_3087_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_matcherName_3082_, v_info_3083_, v___y_3084_, v___y_3085_);
lean_dec(v___y_3085_);
lean_dec(v___y_3084_);
return v_res_3087_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3089_; lean_object* v___x_3090_; 
v___x_3089_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0));
v___x_3090_ = l_Lean_stringToMessageData(v___x_3089_);
return v___x_3090_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; 
v___x_3092_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2));
v___x_3093_ = l_Lean_stringToMessageData(v___x_3092_);
return v___x_3093_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; 
v___x_3099_ = lean_box(0);
v___x_3100_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6));
v___x_3101_ = l_Lean_mkConst(v___x_3100_, v___x_3099_);
return v___x_3101_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3103_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8));
v___x_3104_ = l_Lean_stringToMessageData(v___x_3103_);
return v___x_3104_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(lean_object* v___x_3105_, lean_object* v_a_3106_, lean_object* v___x_3107_, lean_object* v_zs1_3108_, lean_object* v_snd_3109_, uint8_t v___x_3110_, uint8_t v___x_3111_, uint8_t v___x_3112_, lean_object* v_alts_3113_, lean_object* v_zs2_3114_, lean_object* v___ctorRet2_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_){
_start:
{
lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v___x_3121_ = lean_array_get_borrowed(v___x_3105_, v_a_3106_, v___x_3107_);
lean_inc_ref(v_zs1_3108_);
v___x_3122_ = l_Array_append___redArg(v_zs1_3108_, v_zs2_3114_);
lean_inc(v___x_3121_);
v___x_3123_ = l_Lean_Meta_instantiateForall(v___x_3121_, v___x_3122_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_);
if (lean_ptr_tag(v___x_3123_) == 0)
{
lean_object* v_a_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
v_a_3124_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_a_3124_);
lean_dec_ref_known(v___x_3123_, 1);
v___x_3125_ = lean_box(0);
v___x_3126_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_3124_, v___x_3125_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_);
if (lean_ptr_tag(v___x_3126_) == 0)
{
lean_object* v_a_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; 
v_a_3127_ = lean_ctor_get(v___x_3126_, 0);
lean_inc(v_a_3127_);
lean_dec_ref_known(v___x_3126_, 1);
v___x_3128_ = l_Lean_Expr_mvarId_x21(v_a_3127_);
v___x_3129_ = lean_array_get_size(v_snd_3109_);
v___x_3130_ = lean_box(0);
v___x_3131_ = lean_box(0);
lean_inc_ref(v___y_3118_);
v___x_3132_ = l_Lean_Meta_Cases_unifyEqs_x3f(v___x_3129_, v___x_3128_, v___x_3130_, v___x_3131_, v___x_3110_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_);
if (lean_ptr_tag(v___x_3132_) == 0)
{
lean_object* v_a_3133_; 
v_a_3133_ = lean_ctor_get(v___x_3132_, 0);
lean_inc(v_a_3133_);
lean_dec_ref_known(v___x_3132_, 1);
if (lean_obj_tag(v_a_3133_) == 1)
{
lean_object* v_val_3134_; lean_object* v___x_3136_; uint8_t v_isShared_3137_; uint8_t v_isSharedCheck_3181_; 
v_val_3134_ = lean_ctor_get(v_a_3133_, 0);
v_isSharedCheck_3181_ = !lean_is_exclusive(v_a_3133_);
if (v_isSharedCheck_3181_ == 0)
{
v___x_3136_ = v_a_3133_;
v_isShared_3137_ = v_isSharedCheck_3181_;
goto v_resetjp_3135_;
}
else
{
lean_inc(v_val_3134_);
lean_dec(v_a_3133_);
v___x_3136_ = lean_box(0);
v_isShared_3137_ = v_isSharedCheck_3181_;
goto v_resetjp_3135_;
}
v_resetjp_3135_:
{
lean_object* v_fst_3138_; lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3179_; 
v_fst_3138_ = lean_ctor_get(v_val_3134_, 0);
v_isSharedCheck_3179_ = !lean_is_exclusive(v_val_3134_);
if (v_isSharedCheck_3179_ == 0)
{
lean_object* v_unused_3180_; 
v_unused_3180_ = lean_ctor_get(v_val_3134_, 1);
lean_dec(v_unused_3180_);
v___x_3140_ = v_val_3134_;
v_isShared_3141_ = v_isSharedCheck_3179_;
goto v_resetjp_3139_;
}
else
{
lean_inc(v_fst_3138_);
lean_dec(v_val_3134_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3179_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
lean_object* v___y_3143_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; uint8_t v___x_3174_; 
v___x_3171_ = lean_array_get_borrowed(v___x_3105_, v_alts_3113_, v___x_3107_);
v___x_3172_ = lean_array_get_size(v_zs1_3108_);
lean_dec_ref(v_zs1_3108_);
v___x_3173_ = lean_unsigned_to_nat(0u);
v___x_3174_ = lean_nat_dec_eq(v___x_3172_, v___x_3173_);
if (v___x_3174_ == 0)
{
lean_inc(v___x_3171_);
v___y_3143_ = v___x_3171_;
goto v___jp_3142_;
}
else
{
lean_object* v___x_3175_; uint8_t v___x_3176_; 
v___x_3175_ = lean_array_get_size(v_zs2_3114_);
v___x_3176_ = lean_nat_dec_eq(v___x_3175_, v___x_3173_);
if (v___x_3176_ == 0)
{
lean_inc(v___x_3171_);
v___y_3143_ = v___x_3171_;
goto v___jp_3142_;
}
else
{
lean_object* v___x_3177_; lean_object* v___x_3178_; 
v___x_3177_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7);
lean_inc(v___x_3171_);
v___x_3178_ = l_Lean_Expr_app___override(v___x_3171_, v___x_3177_);
v___y_3143_ = v___x_3178_;
goto v___jp_3142_;
}
}
v___jp_3142_:
{
uint8_t v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; 
v___x_3144_ = 0;
v___x_3145_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3145_, 0, v___x_3144_);
lean_ctor_set_uint8(v___x_3145_, 1, v___x_3111_);
lean_ctor_set_uint8(v___x_3145_, 2, v___x_3110_);
lean_ctor_set_uint8(v___x_3145_, 3, v___x_3111_);
lean_inc_ref(v___y_3143_);
lean_inc(v_fst_3138_);
v___x_3146_ = l_Lean_MVarId_apply(v_fst_3138_, v___y_3143_, v___x_3145_, v___x_3131_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_);
if (lean_ptr_tag(v___x_3146_) == 0)
{
lean_object* v_a_3147_; 
v_a_3147_ = lean_ctor_get(v___x_3146_, 0);
lean_inc(v_a_3147_);
lean_dec_ref_known(v___x_3146_, 1);
if (lean_obj_tag(v_a_3147_) == 0)
{
lean_object* v___x_3148_; 
lean_dec_ref(v___y_3143_);
lean_del_object(v___x_3140_);
lean_dec(v_fst_3138_);
lean_del_object(v___x_3136_);
v___x_3148_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_a_3127_, v___y_3117_);
if (lean_ptr_tag(v___x_3148_) == 0)
{
lean_object* v_a_3149_; lean_object* v___x_3150_; 
v_a_3149_ = lean_ctor_get(v___x_3148_, 0);
lean_inc(v_a_3149_);
lean_dec_ref_known(v___x_3148_, 1);
v___x_3150_ = l_Lean_Meta_mkLambdaFVars(v___x_3122_, v_a_3149_, v___x_3110_, v___x_3111_, v___x_3110_, v___x_3111_, v___x_3112_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_);
lean_dec_ref(v___x_3122_);
return v___x_3150_;
}
else
{
lean_dec_ref(v___x_3122_);
return v___x_3148_;
}
}
else
{
lean_object* v___x_3151_; lean_object* v___x_3152_; lean_object* v___x_3154_; 
lean_dec(v_a_3147_);
lean_dec(v_a_3127_);
lean_dec_ref(v___x_3122_);
v___x_3151_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1);
v___x_3152_ = l_Lean_MessageData_ofExpr(v___y_3143_);
if (v_isShared_3141_ == 0)
{
lean_ctor_set_tag(v___x_3140_, 8);
lean_ctor_set(v___x_3140_, 1, v___x_3152_);
lean_ctor_set(v___x_3140_, 0, v___x_3151_);
v___x_3154_ = v___x_3140_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v___x_3151_);
lean_ctor_set(v_reuseFailAlloc_3162_, 1, v___x_3152_);
v___x_3154_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3158_; 
v___x_3155_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3);
v___x_3156_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3156_, 0, v___x_3154_);
lean_ctor_set(v___x_3156_, 1, v___x_3155_);
if (v_isShared_3137_ == 0)
{
lean_ctor_set_tag(v___x_3136_, 2);
lean_ctor_set(v___x_3136_, 0, v_fst_3138_);
v___x_3158_ = v___x_3136_;
goto v_reusejp_3157_;
}
else
{
lean_object* v_reuseFailAlloc_3161_; 
v_reuseFailAlloc_3161_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3161_, 0, v_fst_3138_);
v___x_3158_ = v_reuseFailAlloc_3161_;
goto v_reusejp_3157_;
}
v_reusejp_3157_:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; 
v___x_3159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3159_, 0, v___x_3156_);
lean_ctor_set(v___x_3159_, 1, v___x_3158_);
v___x_3160_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_3159_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_);
return v___x_3160_;
}
}
}
}
else
{
lean_object* v_a_3163_; lean_object* v___x_3165_; uint8_t v_isShared_3166_; uint8_t v_isSharedCheck_3170_; 
lean_dec_ref(v___y_3143_);
lean_del_object(v___x_3140_);
lean_dec(v_fst_3138_);
lean_del_object(v___x_3136_);
lean_dec(v_a_3127_);
lean_dec_ref(v___x_3122_);
v_a_3163_ = lean_ctor_get(v___x_3146_, 0);
v_isSharedCheck_3170_ = !lean_is_exclusive(v___x_3146_);
if (v_isSharedCheck_3170_ == 0)
{
v___x_3165_ = v___x_3146_;
v_isShared_3166_ = v_isSharedCheck_3170_;
goto v_resetjp_3164_;
}
else
{
lean_inc(v_a_3163_);
lean_dec(v___x_3146_);
v___x_3165_ = lean_box(0);
v_isShared_3166_ = v_isSharedCheck_3170_;
goto v_resetjp_3164_;
}
v_resetjp_3164_:
{
lean_object* v___x_3168_; 
if (v_isShared_3166_ == 0)
{
v___x_3168_ = v___x_3165_;
goto v_reusejp_3167_;
}
else
{
lean_object* v_reuseFailAlloc_3169_; 
v_reuseFailAlloc_3169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3169_, 0, v_a_3163_);
v___x_3168_ = v_reuseFailAlloc_3169_;
goto v_reusejp_3167_;
}
v_reusejp_3167_:
{
return v___x_3168_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3182_; lean_object* v___x_3183_; 
lean_dec(v_a_3133_);
lean_dec(v_a_3127_);
lean_dec_ref(v___x_3122_);
lean_dec_ref(v_zs1_3108_);
v___x_3182_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9);
v___x_3183_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_3182_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_);
return v___x_3183_;
}
}
else
{
lean_object* v_a_3184_; lean_object* v___x_3186_; uint8_t v_isShared_3187_; uint8_t v_isSharedCheck_3191_; 
lean_dec(v_a_3127_);
lean_dec_ref(v___x_3122_);
lean_dec_ref(v_zs1_3108_);
v_a_3184_ = lean_ctor_get(v___x_3132_, 0);
v_isSharedCheck_3191_ = !lean_is_exclusive(v___x_3132_);
if (v_isSharedCheck_3191_ == 0)
{
v___x_3186_ = v___x_3132_;
v_isShared_3187_ = v_isSharedCheck_3191_;
goto v_resetjp_3185_;
}
else
{
lean_inc(v_a_3184_);
lean_dec(v___x_3132_);
v___x_3186_ = lean_box(0);
v_isShared_3187_ = v_isSharedCheck_3191_;
goto v_resetjp_3185_;
}
v_resetjp_3185_:
{
lean_object* v___x_3189_; 
if (v_isShared_3187_ == 0)
{
v___x_3189_ = v___x_3186_;
goto v_reusejp_3188_;
}
else
{
lean_object* v_reuseFailAlloc_3190_; 
v_reuseFailAlloc_3190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3190_, 0, v_a_3184_);
v___x_3189_ = v_reuseFailAlloc_3190_;
goto v_reusejp_3188_;
}
v_reusejp_3188_:
{
return v___x_3189_;
}
}
}
}
else
{
lean_dec_ref(v___x_3122_);
lean_dec_ref(v_zs1_3108_);
return v___x_3126_;
}
}
else
{
lean_dec_ref(v___x_3122_);
lean_dec_ref(v_zs1_3108_);
return v___x_3123_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed(lean_object* v___x_3192_, lean_object* v_a_3193_, lean_object* v___x_3194_, lean_object* v_zs1_3195_, lean_object* v_snd_3196_, lean_object* v___x_3197_, lean_object* v___x_3198_, lean_object* v___x_3199_, lean_object* v_alts_3200_, lean_object* v_zs2_3201_, lean_object* v___ctorRet2_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_){
_start:
{
uint8_t v___x_14535__boxed_3208_; uint8_t v___x_14536__boxed_3209_; uint8_t v___x_14537__boxed_3210_; lean_object* v_res_3211_; 
v___x_14535__boxed_3208_ = lean_unbox(v___x_3197_);
v___x_14536__boxed_3209_ = lean_unbox(v___x_3198_);
v___x_14537__boxed_3210_ = lean_unbox(v___x_3199_);
v_res_3211_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(v___x_3192_, v_a_3193_, v___x_3194_, v_zs1_3195_, v_snd_3196_, v___x_14535__boxed_3208_, v___x_14536__boxed_3209_, v___x_14537__boxed_3210_, v_alts_3200_, v_zs2_3201_, v___ctorRet2_3202_, v___y_3203_, v___y_3204_, v___y_3205_, v___y_3206_);
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
lean_dec(v___y_3204_);
lean_dec_ref(v___y_3203_);
lean_dec_ref(v___ctorRet2_3202_);
lean_dec_ref(v_zs2_3201_);
lean_dec_ref(v_alts_3200_);
lean_dec_ref(v_snd_3196_);
lean_dec(v___x_3194_);
lean_dec_ref(v_a_3193_);
lean_dec_ref(v___x_3192_);
return v_res_3211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(lean_object* v___x_3212_, lean_object* v_a_3213_, lean_object* v___x_3214_, lean_object* v_snd_3215_, uint8_t v___x_3216_, uint8_t v___x_3217_, uint8_t v___x_3218_, lean_object* v_alts_3219_, lean_object* v_a_3220_, lean_object* v_zs1_3221_, lean_object* v___ctorRet1_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_){
_start:
{
lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___f_3231_; lean_object* v___x_3232_; 
v___x_3228_ = lean_box(v___x_3216_);
v___x_3229_ = lean_box(v___x_3217_);
v___x_3230_ = lean_box(v___x_3218_);
v___f_3231_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed), 16, 9);
lean_closure_set(v___f_3231_, 0, v___x_3212_);
lean_closure_set(v___f_3231_, 1, v_a_3213_);
lean_closure_set(v___f_3231_, 2, v___x_3214_);
lean_closure_set(v___f_3231_, 3, v_zs1_3221_);
lean_closure_set(v___f_3231_, 4, v_snd_3215_);
lean_closure_set(v___f_3231_, 5, v___x_3228_);
lean_closure_set(v___f_3231_, 6, v___x_3229_);
lean_closure_set(v___f_3231_, 7, v___x_3230_);
lean_closure_set(v___f_3231_, 8, v_alts_3219_);
v___x_3232_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_3220_, v___f_3231_, v___x_3216_, v___y_3223_, v___y_3224_, v___y_3225_, v___y_3226_);
return v___x_3232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed(lean_object* v___x_3233_, lean_object* v_a_3234_, lean_object* v___x_3235_, lean_object* v_snd_3236_, lean_object* v___x_3237_, lean_object* v___x_3238_, lean_object* v___x_3239_, lean_object* v_alts_3240_, lean_object* v_a_3241_, lean_object* v_zs1_3242_, lean_object* v___ctorRet1_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_){
_start:
{
uint8_t v___x_14734__boxed_3249_; uint8_t v___x_14735__boxed_3250_; uint8_t v___x_14736__boxed_3251_; lean_object* v_res_3252_; 
v___x_14734__boxed_3249_ = lean_unbox(v___x_3237_);
v___x_14735__boxed_3250_ = lean_unbox(v___x_3238_);
v___x_14736__boxed_3251_ = lean_unbox(v___x_3239_);
v_res_3252_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(v___x_3233_, v_a_3234_, v___x_3235_, v_snd_3236_, v___x_14734__boxed_3249_, v___x_14735__boxed_3250_, v___x_14736__boxed_3251_, v_alts_3240_, v_a_3241_, v_zs1_3242_, v___ctorRet1_3243_, v___y_3244_, v___y_3245_, v___y_3246_, v___y_3247_);
lean_dec(v___y_3247_);
lean_dec_ref(v___y_3246_);
lean_dec(v___y_3245_);
lean_dec_ref(v___y_3244_);
lean_dec_ref(v___ctorRet1_3243_);
return v_res_3252_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(lean_object* v_tail_3253_, lean_object* v_params_3254_, lean_object* v_a_3255_, lean_object* v_snd_3256_, lean_object* v_alts_3257_, size_t v_sz_3258_, size_t v_i_3259_, lean_object* v_bs_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_){
_start:
{
uint8_t v___x_3266_; 
v___x_3266_ = lean_usize_dec_lt(v_i_3259_, v_sz_3258_);
if (v___x_3266_ == 0)
{
lean_object* v___x_3267_; 
lean_dec_ref(v_alts_3257_);
lean_dec_ref(v_snd_3256_);
lean_dec_ref(v_a_3255_);
lean_dec(v_tail_3253_);
v___x_3267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3267_, 0, v_bs_3260_);
return v___x_3267_;
}
else
{
lean_object* v___x_3268_; uint8_t v___x_3269_; uint8_t v___x_3270_; lean_object* v_v_3271_; lean_object* v___x_3272_; lean_object* v_bs_x27_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
v___x_3268_ = l_Lean_instInhabitedExpr;
v___x_3269_ = 0;
v___x_3270_ = 1;
v_v_3271_ = lean_array_uget(v_bs_3260_, v_i_3259_);
v___x_3272_ = lean_unsigned_to_nat(0u);
v_bs_x27_3273_ = lean_array_uset(v_bs_3260_, v_i_3259_, v___x_3272_);
v___x_3274_ = lean_usize_to_nat(v_i_3259_);
lean_inc(v_tail_3253_);
v___x_3275_ = l_Lean_mkConst(v_v_3271_, v_tail_3253_);
v___x_3276_ = l_Lean_mkAppN(v___x_3275_, v_params_3254_);
v___x_3277_ = lean_infer_type(v___x_3276_, v___y_3261_, v___y_3262_, v___y_3263_, v___y_3264_);
if (lean_ptr_tag(v___x_3277_) == 0)
{
lean_object* v_a_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___f_3282_; lean_object* v___x_3283_; 
v_a_3278_ = lean_ctor_get(v___x_3277_, 0);
lean_inc_n(v_a_3278_, 2);
lean_dec_ref_known(v___x_3277_, 1);
v___x_3279_ = lean_box(v___x_3269_);
v___x_3280_ = lean_box(v___x_3266_);
v___x_3281_ = lean_box(v___x_3270_);
lean_inc_ref(v_alts_3257_);
lean_inc_ref(v_snd_3256_);
lean_inc_ref(v_a_3255_);
v___f_3282_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3282_, 0, v___x_3268_);
lean_closure_set(v___f_3282_, 1, v_a_3255_);
lean_closure_set(v___f_3282_, 2, v___x_3274_);
lean_closure_set(v___f_3282_, 3, v_snd_3256_);
lean_closure_set(v___f_3282_, 4, v___x_3279_);
lean_closure_set(v___f_3282_, 5, v___x_3280_);
lean_closure_set(v___f_3282_, 6, v___x_3281_);
lean_closure_set(v___f_3282_, 7, v_alts_3257_);
lean_closure_set(v___f_3282_, 8, v_a_3278_);
v___x_3283_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_3278_, v___f_3282_, v___x_3269_, v___y_3261_, v___y_3262_, v___y_3263_, v___y_3264_);
if (lean_ptr_tag(v___x_3283_) == 0)
{
lean_object* v_a_3284_; size_t v___x_3285_; size_t v___x_3286_; lean_object* v___x_3287_; 
v_a_3284_ = lean_ctor_get(v___x_3283_, 0);
lean_inc(v_a_3284_);
lean_dec_ref_known(v___x_3283_, 1);
v___x_3285_ = ((size_t)1ULL);
v___x_3286_ = lean_usize_add(v_i_3259_, v___x_3285_);
v___x_3287_ = lean_array_uset(v_bs_x27_3273_, v_i_3259_, v_a_3284_);
v_i_3259_ = v___x_3286_;
v_bs_3260_ = v___x_3287_;
goto _start;
}
else
{
lean_object* v_a_3289_; lean_object* v___x_3291_; uint8_t v_isShared_3292_; uint8_t v_isSharedCheck_3296_; 
lean_dec_ref(v_bs_x27_3273_);
lean_dec_ref(v_alts_3257_);
lean_dec_ref(v_snd_3256_);
lean_dec_ref(v_a_3255_);
lean_dec(v_tail_3253_);
v_a_3289_ = lean_ctor_get(v___x_3283_, 0);
v_isSharedCheck_3296_ = !lean_is_exclusive(v___x_3283_);
if (v_isSharedCheck_3296_ == 0)
{
v___x_3291_ = v___x_3283_;
v_isShared_3292_ = v_isSharedCheck_3296_;
goto v_resetjp_3290_;
}
else
{
lean_inc(v_a_3289_);
lean_dec(v___x_3283_);
v___x_3291_ = lean_box(0);
v_isShared_3292_ = v_isSharedCheck_3296_;
goto v_resetjp_3290_;
}
v_resetjp_3290_:
{
lean_object* v___x_3294_; 
if (v_isShared_3292_ == 0)
{
v___x_3294_ = v___x_3291_;
goto v_reusejp_3293_;
}
else
{
lean_object* v_reuseFailAlloc_3295_; 
v_reuseFailAlloc_3295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3295_, 0, v_a_3289_);
v___x_3294_ = v_reuseFailAlloc_3295_;
goto v_reusejp_3293_;
}
v_reusejp_3293_:
{
return v___x_3294_;
}
}
}
}
else
{
lean_object* v_a_3297_; lean_object* v___x_3299_; uint8_t v_isShared_3300_; uint8_t v_isSharedCheck_3304_; 
lean_dec(v___x_3274_);
lean_dec_ref(v_bs_x27_3273_);
lean_dec_ref(v_alts_3257_);
lean_dec_ref(v_snd_3256_);
lean_dec_ref(v_a_3255_);
lean_dec(v_tail_3253_);
v_a_3297_ = lean_ctor_get(v___x_3277_, 0);
v_isSharedCheck_3304_ = !lean_is_exclusive(v___x_3277_);
if (v_isSharedCheck_3304_ == 0)
{
v___x_3299_ = v___x_3277_;
v_isShared_3300_ = v_isSharedCheck_3304_;
goto v_resetjp_3298_;
}
else
{
lean_inc(v_a_3297_);
lean_dec(v___x_3277_);
v___x_3299_ = lean_box(0);
v_isShared_3300_ = v_isSharedCheck_3304_;
goto v_resetjp_3298_;
}
v_resetjp_3298_:
{
lean_object* v___x_3302_; 
if (v_isShared_3300_ == 0)
{
v___x_3302_ = v___x_3299_;
goto v_reusejp_3301_;
}
else
{
lean_object* v_reuseFailAlloc_3303_; 
v_reuseFailAlloc_3303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3303_, 0, v_a_3297_);
v___x_3302_ = v_reuseFailAlloc_3303_;
goto v_reusejp_3301_;
}
v_reusejp_3301_:
{
return v___x_3302_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___boxed(lean_object* v_tail_3305_, lean_object* v_params_3306_, lean_object* v_a_3307_, lean_object* v_snd_3308_, lean_object* v_alts_3309_, lean_object* v_sz_3310_, lean_object* v_i_3311_, lean_object* v_bs_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_){
_start:
{
size_t v_sz_boxed_3318_; size_t v_i_boxed_3319_; lean_object* v_res_3320_; 
v_sz_boxed_3318_ = lean_unbox_usize(v_sz_3310_);
lean_dec(v_sz_3310_);
v_i_boxed_3319_ = lean_unbox_usize(v_i_3311_);
lean_dec(v_i_3311_);
v_res_3320_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_3305_, v_params_3306_, v_a_3307_, v_snd_3308_, v_alts_3309_, v_sz_boxed_3318_, v_i_boxed_3319_, v_bs_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_);
lean_dec(v___y_3316_);
lean_dec_ref(v___y_3315_);
lean_dec(v___y_3314_);
lean_dec_ref(v___y_3313_);
lean_dec_ref(v_params_3306_);
return v_res_3320_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___lam__3___closed__0(void){
_start:
{
lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; 
v___x_3321_ = lean_box(0);
v___x_3322_ = lean_unsigned_to_nat(16u);
v___x_3323_ = lean_mk_array(v___x_3322_, v___x_3321_);
return v___x_3323_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3(lean_object* v_motive_3324_, lean_object* v___x_3325_, uint8_t v___x_3326_, uint8_t v___x_3327_, uint8_t v___x_3328_, lean_object* v_ism1_x27_3329_, lean_object* v_is_3330_, lean_object* v___x_3331_, lean_object* v___x_3332_, lean_object* v___x_3333_, lean_object* v___x_3334_, lean_object* v_params_3335_, lean_object* v___x_3336_, lean_object* v___x_3337_, lean_object* v_heq_3338_, lean_object* v_val_3339_, lean_object* v_tail_3340_, lean_object* v_alts_3341_, size_t v_sz_3342_, size_t v___x_3343_, lean_object* v___x_3344_, lean_object* v___x_3345_, lean_object* v_declName_3346_, lean_object* v_levelParams_3347_, lean_object* v_numIndices_3348_, lean_object* v___x_3349_, lean_object* v___x_3350_, lean_object* v_numParams_3351_, lean_object* v_snd_3352_, lean_object* v_ism2_x27_3353_, lean_object* v_x_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_){
_start:
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___f_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v___x_3360_ = lean_box(v___x_3326_);
v___x_3361_ = lean_box(v___x_3327_);
v___x_3362_ = lean_box(v___x_3328_);
lean_inc_ref(v___x_3331_);
lean_inc_ref_n(v_is_3330_, 2);
lean_inc_ref(v_ism1_x27_3329_);
lean_inc_ref(v_motive_3324_);
v___f_3363_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3363_, 0, v_motive_3324_);
lean_closure_set(v___f_3363_, 1, v___x_3325_);
lean_closure_set(v___f_3363_, 2, v___x_3360_);
lean_closure_set(v___f_3363_, 3, v___x_3361_);
lean_closure_set(v___f_3363_, 4, v___x_3362_);
lean_closure_set(v___f_3363_, 5, v_ism1_x27_3329_);
lean_closure_set(v___f_3363_, 6, v_ism2_x27_3353_);
lean_closure_set(v___f_3363_, 7, v_is_3330_);
lean_closure_set(v___f_3363_, 8, v___x_3331_);
lean_inc_ref(v___x_3332_);
v___x_3364_ = lean_array_push(v_is_3330_, v___x_3332_);
v___x_3365_ = l_Lean_Meta_withNewEqs___redArg(v___x_3364_, v_ism1_x27_3329_, v___f_3363_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
if (lean_ptr_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; lean_object* v_fst_3367_; lean_object* v_snd_3368_; lean_object* v___x_3370_; uint8_t v_isShared_3371_; uint8_t v_isSharedCheck_3466_; 
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc(v_a_3366_);
lean_dec_ref_known(v___x_3365_, 1);
v_fst_3367_ = lean_ctor_get(v_a_3366_, 0);
v_snd_3368_ = lean_ctor_get(v_a_3366_, 1);
v_isSharedCheck_3466_ = !lean_is_exclusive(v_a_3366_);
if (v_isSharedCheck_3466_ == 0)
{
v___x_3370_ = v_a_3366_;
v_isShared_3371_ = v_isSharedCheck_3466_;
goto v_resetjp_3369_;
}
else
{
lean_inc(v_snd_3368_);
lean_inc(v_fst_3367_);
lean_dec(v_a_3366_);
v___x_3370_ = lean_box(0);
v_isShared_3371_ = v_isSharedCheck_3466_;
goto v_resetjp_3369_;
}
v_resetjp_3369_:
{
lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; 
v___x_3372_ = l_Lean_mkConst(v___x_3333_, v___x_3334_);
v___x_3373_ = l_Lean_mkAppN(v___x_3372_, v_params_3335_);
v___x_3374_ = l_Lean_Expr_app___override(v___x_3373_, v_fst_3367_);
lean_inc_ref(v_is_3330_);
v___x_3375_ = l_Array_append___redArg(v_is_3330_, v___x_3336_);
v___x_3376_ = l_Array_append___redArg(v___x_3375_, v_is_3330_);
v___x_3377_ = l_Array_append___redArg(v___x_3376_, v___x_3337_);
v___x_3378_ = l_Lean_mkAppN(v___x_3374_, v___x_3377_);
lean_dec_ref(v___x_3377_);
lean_inc_ref(v_heq_3338_);
v___x_3379_ = l_Lean_Expr_app___override(v___x_3378_, v_heq_3338_);
v___x_3380_ = l_Lean_InductiveVal_numCtors(v_val_3339_);
lean_inc_ref(v___x_3379_);
v___x_3381_ = l_Lean_Meta_inferArgumentTypesN(v___x_3380_, v___x_3379_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
if (lean_ptr_tag(v___x_3381_) == 0)
{
lean_object* v_a_3382_; lean_object* v___x_3383_; 
v_a_3382_ = lean_ctor_get(v___x_3381_, 0);
lean_inc(v_a_3382_);
lean_dec_ref_known(v___x_3381_, 1);
lean_inc_ref(v_alts_3341_);
lean_inc(v_snd_3368_);
v___x_3383_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_3340_, v_params_3335_, v_a_3382_, v_snd_3368_, v_alts_3341_, v_sz_3342_, v___x_3343_, v___x_3344_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
if (lean_ptr_tag(v___x_3383_) == 0)
{
lean_object* v_a_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; 
v_a_3384_ = lean_ctor_get(v___x_3383_, 0);
lean_inc(v_a_3384_);
lean_dec_ref_known(v___x_3383_, 1);
v___x_3385_ = l_Lean_mkAppN(v___x_3379_, v_a_3384_);
lean_dec(v_a_3384_);
v___x_3386_ = l_Lean_mkAppN(v___x_3385_, v_snd_3368_);
lean_dec(v_snd_3368_);
lean_inc_ref(v___x_3345_);
v___x_3387_ = lean_array_push(v___x_3345_, v_motive_3324_);
v___x_3388_ = l_Array_append___redArg(v_params_3335_, v___x_3387_);
lean_dec_ref(v___x_3387_);
v___x_3389_ = l_Array_append___redArg(v___x_3388_, v_is_3330_);
lean_dec_ref(v_is_3330_);
v___x_3390_ = lean_unsigned_to_nat(2u);
v___x_3391_ = lean_mk_empty_array_with_capacity(v___x_3390_);
v___x_3392_ = lean_array_push(v___x_3391_, v___x_3332_);
v___x_3393_ = lean_array_push(v___x_3392_, v___x_3331_);
v___x_3394_ = l_Array_append___redArg(v___x_3389_, v___x_3393_);
lean_dec_ref(v___x_3393_);
v___x_3395_ = lean_array_push(v___x_3345_, v_heq_3338_);
v___x_3396_ = l_Array_append___redArg(v___x_3394_, v___x_3395_);
lean_dec_ref(v___x_3395_);
v___x_3397_ = l_Array_append___redArg(v___x_3396_, v_alts_3341_);
lean_dec_ref(v_alts_3341_);
v___x_3398_ = l_Lean_Meta_mkLambdaFVars(v___x_3397_, v___x_3386_, v___x_3326_, v___x_3327_, v___x_3326_, v___x_3327_, v___x_3328_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
lean_dec_ref(v___x_3397_);
if (lean_ptr_tag(v___x_3398_) == 0)
{
lean_object* v_a_3399_; lean_object* v___x_3400_; 
v_a_3399_ = lean_ctor_get(v___x_3398_, 0);
lean_inc_n(v_a_3399_, 2);
lean_dec_ref_known(v___x_3398_, 1);
v___x_3400_ = lean_infer_type(v_a_3399_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
if (lean_ptr_tag(v___x_3400_) == 0)
{
lean_object* v_a_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v_a_3404_; lean_object* v___x_3406_; uint8_t v_isShared_3407_; uint8_t v_isSharedCheck_3433_; 
v_a_3401_ = lean_ctor_get(v___x_3400_, 0);
lean_inc(v_a_3401_);
lean_dec_ref_known(v___x_3400_, 1);
v___x_3402_ = lean_box(1);
lean_inc(v_declName_3346_);
v___x_3403_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_declName_3346_, v_levelParams_3347_, v_a_3401_, v_a_3399_, v___x_3402_, v___y_3358_);
v_a_3404_ = lean_ctor_get(v___x_3403_, 0);
v_isSharedCheck_3433_ = !lean_is_exclusive(v___x_3403_);
if (v_isSharedCheck_3433_ == 0)
{
v___x_3406_ = v___x_3403_;
v_isShared_3407_ = v_isSharedCheck_3433_;
goto v_resetjp_3405_;
}
else
{
lean_inc(v_a_3404_);
lean_dec(v___x_3403_);
v___x_3406_ = lean_box(0);
v_isShared_3407_ = v_isSharedCheck_3433_;
goto v_resetjp_3405_;
}
v_resetjp_3405_:
{
lean_object* v___x_3409_; 
if (v_isShared_3407_ == 0)
{
lean_ctor_set_tag(v___x_3406_, 1);
v___x_3409_ = v___x_3406_;
goto v_reusejp_3408_;
}
else
{
lean_object* v_reuseFailAlloc_3432_; 
v_reuseFailAlloc_3432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3432_, 0, v_a_3404_);
v___x_3409_ = v_reuseFailAlloc_3432_;
goto v_reusejp_3408_;
}
v_reusejp_3408_:
{
lean_object* v___x_3410_; lean_object* v___f_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3418_; 
v___x_3410_ = lean_box(v___x_3326_);
lean_inc_ref(v___x_3409_);
v___f_3411_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__2___boxed), 7, 2);
lean_closure_set(v___f_3411_, 0, v___x_3409_);
lean_closure_set(v___f_3411_, 1, v___x_3410_);
v___x_3412_ = lean_nat_add(v_numIndices_3348_, v___x_3349_);
lean_inc(v___x_3350_);
v___x_3413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3350_);
v___x_3414_ = lean_box(0);
lean_inc(v___x_3412_);
v___x_3415_ = lean_mk_array(v___x_3412_, v___x_3414_);
v___x_3416_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___lam__3___closed__0, &l_Lean_mkCasesOnSameCtor___lam__3___closed__0_once, _init_l_Lean_mkCasesOnSameCtor___lam__3___closed__0);
if (v_isShared_3371_ == 0)
{
lean_ctor_set(v___x_3370_, 1, v___x_3416_);
lean_ctor_set(v___x_3370_, 0, v___x_3350_);
v___x_3418_ = v___x_3370_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3431_; 
v_reuseFailAlloc_3431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3431_, 0, v___x_3350_);
lean_ctor_set(v_reuseFailAlloc_3431_, 1, v___x_3416_);
v___x_3418_ = v_reuseFailAlloc_3431_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
lean_object* v___x_3419_; uint8_t v___y_3421_; uint8_t v___x_3430_; 
v___x_3419_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3419_, 0, v_numParams_3351_);
lean_ctor_set(v___x_3419_, 1, v___x_3412_);
lean_ctor_set(v___x_3419_, 2, v_snd_3352_);
lean_ctor_set(v___x_3419_, 3, v___x_3413_);
lean_ctor_set(v___x_3419_, 4, v___x_3415_);
lean_ctor_set(v___x_3419_, 5, v___x_3418_);
v___x_3430_ = l_Lean_isPrivateName(v_declName_3346_);
if (v___x_3430_ == 0)
{
v___y_3421_ = v___x_3327_;
goto v___jp_3420_;
}
else
{
v___y_3421_ = v___x_3326_;
goto v___jp_3420_;
}
v___jp_3420_:
{
lean_object* v___x_3422_; 
v___x_3422_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v___f_3411_, v___y_3421_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
if (lean_ptr_tag(v___x_3422_) == 0)
{
lean_object* v___x_3423_; lean_object* v___x_3424_; 
lean_dec_ref_known(v___x_3422_, 1);
v___x_3423_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v_declName_3346_);
v___x_3424_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v___x_3423_, v_declName_3346_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
if (lean_ptr_tag(v___x_3424_) == 0)
{
lean_object* v___x_3425_; uint8_t v___x_3426_; lean_object* v___x_3427_; 
lean_dec_ref_known(v___x_3424_, 1);
lean_inc_n(v_declName_3346_, 2);
v___x_3425_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_declName_3346_, v___x_3419_, v___y_3356_, v___y_3358_);
lean_dec_ref(v___x_3425_);
v___x_3426_ = 0;
v___x_3427_ = l_Lean_Meta_setInlineAttribute(v_declName_3346_, v___x_3426_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_);
if (lean_ptr_tag(v___x_3427_) == 0)
{
lean_object* v___x_3428_; 
lean_dec_ref_known(v___x_3427_, 1);
v___x_3428_ = l_Lean_enableRealizationsForConst(v_declName_3346_, v___y_3357_, v___y_3358_);
if (lean_ptr_tag(v___x_3428_) == 0)
{
lean_object* v___x_3429_; 
lean_dec_ref_known(v___x_3428_, 1);
v___x_3429_ = l_Lean_compileDecl(v___x_3409_, v___x_3327_, v___y_3357_, v___y_3358_);
return v___x_3429_;
}
else
{
lean_dec_ref(v___x_3409_);
return v___x_3428_;
}
}
else
{
lean_dec_ref(v___x_3409_);
lean_dec(v_declName_3346_);
return v___x_3427_;
}
}
else
{
lean_dec_ref_known(v___x_3419_, 6);
lean_dec_ref(v___x_3409_);
lean_dec(v_declName_3346_);
return v___x_3424_;
}
}
else
{
lean_dec_ref_known(v___x_3419_, 6);
lean_dec_ref(v___x_3409_);
lean_dec(v_declName_3346_);
return v___x_3422_;
}
}
}
}
}
}
else
{
lean_object* v_a_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3441_; 
lean_dec(v_a_3399_);
lean_del_object(v___x_3370_);
lean_dec_ref(v_snd_3352_);
lean_dec(v_numParams_3351_);
lean_dec(v___x_3350_);
lean_dec(v_levelParams_3347_);
lean_dec(v_declName_3346_);
v_a_3434_ = lean_ctor_get(v___x_3400_, 0);
v_isSharedCheck_3441_ = !lean_is_exclusive(v___x_3400_);
if (v_isSharedCheck_3441_ == 0)
{
v___x_3436_ = v___x_3400_;
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_a_3434_);
lean_dec(v___x_3400_);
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
lean_del_object(v___x_3370_);
lean_dec_ref(v_snd_3352_);
lean_dec(v_numParams_3351_);
lean_dec(v___x_3350_);
lean_dec(v_levelParams_3347_);
lean_dec(v_declName_3346_);
v_a_3442_ = lean_ctor_get(v___x_3398_, 0);
v_isSharedCheck_3449_ = !lean_is_exclusive(v___x_3398_);
if (v_isSharedCheck_3449_ == 0)
{
v___x_3444_ = v___x_3398_;
v_isShared_3445_ = v_isSharedCheck_3449_;
goto v_resetjp_3443_;
}
else
{
lean_inc(v_a_3442_);
lean_dec(v___x_3398_);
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
lean_dec_ref(v___x_3379_);
lean_del_object(v___x_3370_);
lean_dec(v_snd_3368_);
lean_dec_ref(v_snd_3352_);
lean_dec(v_numParams_3351_);
lean_dec(v___x_3350_);
lean_dec(v_levelParams_3347_);
lean_dec(v_declName_3346_);
lean_dec_ref(v___x_3345_);
lean_dec_ref(v_alts_3341_);
lean_dec_ref(v_heq_3338_);
lean_dec_ref(v_params_3335_);
lean_dec_ref(v___x_3332_);
lean_dec_ref(v___x_3331_);
lean_dec_ref(v_is_3330_);
lean_dec_ref(v_motive_3324_);
v_a_3450_ = lean_ctor_get(v___x_3383_, 0);
v_isSharedCheck_3457_ = !lean_is_exclusive(v___x_3383_);
if (v_isSharedCheck_3457_ == 0)
{
v___x_3452_ = v___x_3383_;
v_isShared_3453_ = v_isSharedCheck_3457_;
goto v_resetjp_3451_;
}
else
{
lean_inc(v_a_3450_);
lean_dec(v___x_3383_);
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
lean_dec_ref(v___x_3379_);
lean_del_object(v___x_3370_);
lean_dec(v_snd_3368_);
lean_dec_ref(v_snd_3352_);
lean_dec(v_numParams_3351_);
lean_dec(v___x_3350_);
lean_dec(v_levelParams_3347_);
lean_dec(v_declName_3346_);
lean_dec_ref(v___x_3345_);
lean_dec_ref(v___x_3344_);
lean_dec_ref(v_alts_3341_);
lean_dec(v_tail_3340_);
lean_dec_ref(v_heq_3338_);
lean_dec_ref(v_params_3335_);
lean_dec_ref(v___x_3332_);
lean_dec_ref(v___x_3331_);
lean_dec_ref(v_is_3330_);
lean_dec_ref(v_motive_3324_);
v_a_3458_ = lean_ctor_get(v___x_3381_, 0);
v_isSharedCheck_3465_ = !lean_is_exclusive(v___x_3381_);
if (v_isSharedCheck_3465_ == 0)
{
v___x_3460_ = v___x_3381_;
v_isShared_3461_ = v_isSharedCheck_3465_;
goto v_resetjp_3459_;
}
else
{
lean_inc(v_a_3458_);
lean_dec(v___x_3381_);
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
lean_object* v_a_3467_; lean_object* v___x_3469_; uint8_t v_isShared_3470_; uint8_t v_isSharedCheck_3474_; 
lean_dec_ref(v_snd_3352_);
lean_dec(v_numParams_3351_);
lean_dec(v___x_3350_);
lean_dec(v_levelParams_3347_);
lean_dec(v_declName_3346_);
lean_dec_ref(v___x_3345_);
lean_dec_ref(v___x_3344_);
lean_dec_ref(v_alts_3341_);
lean_dec(v_tail_3340_);
lean_dec_ref(v_heq_3338_);
lean_dec_ref(v_params_3335_);
lean_dec(v___x_3334_);
lean_dec(v___x_3333_);
lean_dec_ref(v___x_3332_);
lean_dec_ref(v___x_3331_);
lean_dec_ref(v_is_3330_);
lean_dec_ref(v_motive_3324_);
v_a_3467_ = lean_ctor_get(v___x_3365_, 0);
v_isSharedCheck_3474_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3474_ == 0)
{
v___x_3469_ = v___x_3365_;
v_isShared_3470_ = v_isSharedCheck_3474_;
goto v_resetjp_3468_;
}
else
{
lean_inc(v_a_3467_);
lean_dec(v___x_3365_);
v___x_3469_ = lean_box(0);
v_isShared_3470_ = v_isSharedCheck_3474_;
goto v_resetjp_3468_;
}
v_resetjp_3468_:
{
lean_object* v___x_3472_; 
if (v_isShared_3470_ == 0)
{
v___x_3472_ = v___x_3469_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3473_; 
v_reuseFailAlloc_3473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3473_, 0, v_a_3467_);
v___x_3472_ = v_reuseFailAlloc_3473_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
return v___x_3472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3___boxed(lean_object** _args){
lean_object* v_motive_3475_ = _args[0];
lean_object* v___x_3476_ = _args[1];
lean_object* v___x_3477_ = _args[2];
lean_object* v___x_3478_ = _args[3];
lean_object* v___x_3479_ = _args[4];
lean_object* v_ism1_x27_3480_ = _args[5];
lean_object* v_is_3481_ = _args[6];
lean_object* v___x_3482_ = _args[7];
lean_object* v___x_3483_ = _args[8];
lean_object* v___x_3484_ = _args[9];
lean_object* v___x_3485_ = _args[10];
lean_object* v_params_3486_ = _args[11];
lean_object* v___x_3487_ = _args[12];
lean_object* v___x_3488_ = _args[13];
lean_object* v_heq_3489_ = _args[14];
lean_object* v_val_3490_ = _args[15];
lean_object* v_tail_3491_ = _args[16];
lean_object* v_alts_3492_ = _args[17];
lean_object* v_sz_3493_ = _args[18];
lean_object* v___x_3494_ = _args[19];
lean_object* v___x_3495_ = _args[20];
lean_object* v___x_3496_ = _args[21];
lean_object* v_declName_3497_ = _args[22];
lean_object* v_levelParams_3498_ = _args[23];
lean_object* v_numIndices_3499_ = _args[24];
lean_object* v___x_3500_ = _args[25];
lean_object* v___x_3501_ = _args[26];
lean_object* v_numParams_3502_ = _args[27];
lean_object* v_snd_3503_ = _args[28];
lean_object* v_ism2_x27_3504_ = _args[29];
lean_object* v_x_3505_ = _args[30];
lean_object* v___y_3506_ = _args[31];
lean_object* v___y_3507_ = _args[32];
lean_object* v___y_3508_ = _args[33];
lean_object* v___y_3509_ = _args[34];
lean_object* v___y_3510_ = _args[35];
_start:
{
uint8_t v___x_14884__boxed_3511_; uint8_t v___x_14885__boxed_3512_; uint8_t v___x_14886__boxed_3513_; size_t v_sz_boxed_3514_; size_t v___x_14895__boxed_3515_; lean_object* v_res_3516_; 
v___x_14884__boxed_3511_ = lean_unbox(v___x_3477_);
v___x_14885__boxed_3512_ = lean_unbox(v___x_3478_);
v___x_14886__boxed_3513_ = lean_unbox(v___x_3479_);
v_sz_boxed_3514_ = lean_unbox_usize(v_sz_3493_);
lean_dec(v_sz_3493_);
v___x_14895__boxed_3515_ = lean_unbox_usize(v___x_3494_);
lean_dec(v___x_3494_);
v_res_3516_ = l_Lean_mkCasesOnSameCtor___lam__3(v_motive_3475_, v___x_3476_, v___x_14884__boxed_3511_, v___x_14885__boxed_3512_, v___x_14886__boxed_3513_, v_ism1_x27_3480_, v_is_3481_, v___x_3482_, v___x_3483_, v___x_3484_, v___x_3485_, v_params_3486_, v___x_3487_, v___x_3488_, v_heq_3489_, v_val_3490_, v_tail_3491_, v_alts_3492_, v_sz_boxed_3514_, v___x_14895__boxed_3515_, v___x_3495_, v___x_3496_, v_declName_3497_, v_levelParams_3498_, v_numIndices_3499_, v___x_3500_, v___x_3501_, v_numParams_3502_, v_snd_3503_, v_ism2_x27_3504_, v_x_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_);
lean_dec(v___y_3509_);
lean_dec_ref(v___y_3508_);
lean_dec(v___y_3507_);
lean_dec_ref(v___y_3506_);
lean_dec_ref(v_x_3505_);
lean_dec(v___x_3500_);
lean_dec(v_numIndices_3499_);
lean_dec_ref(v_val_3490_);
lean_dec_ref(v___x_3488_);
lean_dec_ref(v___x_3487_);
return v_res_3516_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4(lean_object* v_motive_3517_, lean_object* v___x_3518_, uint8_t v___x_3519_, uint8_t v___x_3520_, uint8_t v___x_3521_, lean_object* v_is_3522_, lean_object* v___x_3523_, lean_object* v___x_3524_, lean_object* v___x_3525_, lean_object* v___x_3526_, lean_object* v_params_3527_, lean_object* v___x_3528_, lean_object* v___x_3529_, lean_object* v_heq_3530_, lean_object* v_val_3531_, lean_object* v_tail_3532_, lean_object* v_alts_3533_, size_t v_sz_3534_, size_t v___x_3535_, lean_object* v___x_3536_, lean_object* v___x_3537_, lean_object* v_declName_3538_, lean_object* v_levelParams_3539_, lean_object* v_numIndices_3540_, lean_object* v___x_3541_, lean_object* v___x_3542_, lean_object* v_numParams_3543_, lean_object* v_snd_3544_, lean_object* v___x_3545_, lean_object* v___x_3546_, lean_object* v_ism1_x27_3547_, lean_object* v_x_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_){
_start:
{
lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___f_3559_; lean_object* v___x_3560_; 
v___x_3554_ = lean_box(v___x_3519_);
v___x_3555_ = lean_box(v___x_3520_);
v___x_3556_ = lean_box(v___x_3521_);
v___x_3557_ = lean_box_usize(v_sz_3534_);
v___x_3558_ = lean_box_usize(v___x_3535_);
v___f_3559_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__3___boxed), 36, 29);
lean_closure_set(v___f_3559_, 0, v_motive_3517_);
lean_closure_set(v___f_3559_, 1, v___x_3518_);
lean_closure_set(v___f_3559_, 2, v___x_3554_);
lean_closure_set(v___f_3559_, 3, v___x_3555_);
lean_closure_set(v___f_3559_, 4, v___x_3556_);
lean_closure_set(v___f_3559_, 5, v_ism1_x27_3547_);
lean_closure_set(v___f_3559_, 6, v_is_3522_);
lean_closure_set(v___f_3559_, 7, v___x_3523_);
lean_closure_set(v___f_3559_, 8, v___x_3524_);
lean_closure_set(v___f_3559_, 9, v___x_3525_);
lean_closure_set(v___f_3559_, 10, v___x_3526_);
lean_closure_set(v___f_3559_, 11, v_params_3527_);
lean_closure_set(v___f_3559_, 12, v___x_3528_);
lean_closure_set(v___f_3559_, 13, v___x_3529_);
lean_closure_set(v___f_3559_, 14, v_heq_3530_);
lean_closure_set(v___f_3559_, 15, v_val_3531_);
lean_closure_set(v___f_3559_, 16, v_tail_3532_);
lean_closure_set(v___f_3559_, 17, v_alts_3533_);
lean_closure_set(v___f_3559_, 18, v___x_3557_);
lean_closure_set(v___f_3559_, 19, v___x_3558_);
lean_closure_set(v___f_3559_, 20, v___x_3536_);
lean_closure_set(v___f_3559_, 21, v___x_3537_);
lean_closure_set(v___f_3559_, 22, v_declName_3538_);
lean_closure_set(v___f_3559_, 23, v_levelParams_3539_);
lean_closure_set(v___f_3559_, 24, v_numIndices_3540_);
lean_closure_set(v___f_3559_, 25, v___x_3541_);
lean_closure_set(v___f_3559_, 26, v___x_3542_);
lean_closure_set(v___f_3559_, 27, v_numParams_3543_);
lean_closure_set(v___f_3559_, 28, v_snd_3544_);
v___x_3560_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_3545_, v___x_3546_, v___f_3559_, v___x_3519_, v___x_3519_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_);
return v___x_3560_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4___boxed(lean_object** _args){
lean_object* v_motive_3561_ = _args[0];
lean_object* v___x_3562_ = _args[1];
lean_object* v___x_3563_ = _args[2];
lean_object* v___x_3564_ = _args[3];
lean_object* v___x_3565_ = _args[4];
lean_object* v_is_3566_ = _args[5];
lean_object* v___x_3567_ = _args[6];
lean_object* v___x_3568_ = _args[7];
lean_object* v___x_3569_ = _args[8];
lean_object* v___x_3570_ = _args[9];
lean_object* v_params_3571_ = _args[10];
lean_object* v___x_3572_ = _args[11];
lean_object* v___x_3573_ = _args[12];
lean_object* v_heq_3574_ = _args[13];
lean_object* v_val_3575_ = _args[14];
lean_object* v_tail_3576_ = _args[15];
lean_object* v_alts_3577_ = _args[16];
lean_object* v_sz_3578_ = _args[17];
lean_object* v___x_3579_ = _args[18];
lean_object* v___x_3580_ = _args[19];
lean_object* v___x_3581_ = _args[20];
lean_object* v_declName_3582_ = _args[21];
lean_object* v_levelParams_3583_ = _args[22];
lean_object* v_numIndices_3584_ = _args[23];
lean_object* v___x_3585_ = _args[24];
lean_object* v___x_3586_ = _args[25];
lean_object* v_numParams_3587_ = _args[26];
lean_object* v_snd_3588_ = _args[27];
lean_object* v___x_3589_ = _args[28];
lean_object* v___x_3590_ = _args[29];
lean_object* v_ism1_x27_3591_ = _args[30];
lean_object* v_x_3592_ = _args[31];
lean_object* v___y_3593_ = _args[32];
lean_object* v___y_3594_ = _args[33];
lean_object* v___y_3595_ = _args[34];
lean_object* v___y_3596_ = _args[35];
lean_object* v___y_3597_ = _args[36];
_start:
{
uint8_t v___x_15200__boxed_3598_; uint8_t v___x_15201__boxed_3599_; uint8_t v___x_15202__boxed_3600_; size_t v_sz_boxed_3601_; size_t v___x_15211__boxed_3602_; lean_object* v_res_3603_; 
v___x_15200__boxed_3598_ = lean_unbox(v___x_3563_);
v___x_15201__boxed_3599_ = lean_unbox(v___x_3564_);
v___x_15202__boxed_3600_ = lean_unbox(v___x_3565_);
v_sz_boxed_3601_ = lean_unbox_usize(v_sz_3578_);
lean_dec(v_sz_3578_);
v___x_15211__boxed_3602_ = lean_unbox_usize(v___x_3579_);
lean_dec(v___x_3579_);
v_res_3603_ = l_Lean_mkCasesOnSameCtor___lam__4(v_motive_3561_, v___x_3562_, v___x_15200__boxed_3598_, v___x_15201__boxed_3599_, v___x_15202__boxed_3600_, v_is_3566_, v___x_3567_, v___x_3568_, v___x_3569_, v___x_3570_, v_params_3571_, v___x_3572_, v___x_3573_, v_heq_3574_, v_val_3575_, v_tail_3576_, v_alts_3577_, v_sz_boxed_3601_, v___x_15211__boxed_3602_, v___x_3580_, v___x_3581_, v_declName_3582_, v_levelParams_3583_, v_numIndices_3584_, v___x_3585_, v___x_3586_, v_numParams_3587_, v_snd_3588_, v___x_3589_, v___x_3590_, v_ism1_x27_3591_, v_x_3592_, v___y_3593_, v___y_3594_, v___y_3595_, v___y_3596_);
lean_dec(v___y_3596_);
lean_dec_ref(v___y_3595_);
lean_dec(v___y_3594_);
lean_dec_ref(v___y_3593_);
lean_dec_ref(v_x_3592_);
return v_res_3603_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5(lean_object* v_numIndices_3604_, lean_object* v___x_3605_, lean_object* v_motive_3606_, lean_object* v___x_3607_, uint8_t v___x_3608_, uint8_t v___x_3609_, uint8_t v___x_3610_, lean_object* v_is_3611_, lean_object* v___x_3612_, lean_object* v___x_3613_, lean_object* v___x_3614_, lean_object* v___x_3615_, lean_object* v_params_3616_, lean_object* v___x_3617_, lean_object* v___x_3618_, lean_object* v_heq_3619_, lean_object* v_val_3620_, lean_object* v_tail_3621_, size_t v_sz_3622_, size_t v___x_3623_, lean_object* v___x_3624_, lean_object* v___x_3625_, lean_object* v_declName_3626_, lean_object* v_levelParams_3627_, lean_object* v___x_3628_, lean_object* v___x_3629_, lean_object* v_numParams_3630_, lean_object* v_snd_3631_, lean_object* v___x_3632_, lean_object* v_alts_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_){
_start:
{
lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___f_3646_; lean_object* v___x_3647_; 
v___x_3639_ = lean_nat_add(v_numIndices_3604_, v___x_3605_);
v___x_3640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3640_, 0, v___x_3639_);
v___x_3641_ = lean_box(v___x_3608_);
v___x_3642_ = lean_box(v___x_3609_);
v___x_3643_ = lean_box(v___x_3610_);
v___x_3644_ = lean_box_usize(v_sz_3622_);
v___x_3645_ = lean_box_usize(v___x_3623_);
lean_inc_ref(v___x_3640_);
lean_inc_ref(v___x_3632_);
v___f_3646_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__4___boxed), 37, 30);
lean_closure_set(v___f_3646_, 0, v_motive_3606_);
lean_closure_set(v___f_3646_, 1, v___x_3607_);
lean_closure_set(v___f_3646_, 2, v___x_3641_);
lean_closure_set(v___f_3646_, 3, v___x_3642_);
lean_closure_set(v___f_3646_, 4, v___x_3643_);
lean_closure_set(v___f_3646_, 5, v_is_3611_);
lean_closure_set(v___f_3646_, 6, v___x_3612_);
lean_closure_set(v___f_3646_, 7, v___x_3613_);
lean_closure_set(v___f_3646_, 8, v___x_3614_);
lean_closure_set(v___f_3646_, 9, v___x_3615_);
lean_closure_set(v___f_3646_, 10, v_params_3616_);
lean_closure_set(v___f_3646_, 11, v___x_3617_);
lean_closure_set(v___f_3646_, 12, v___x_3618_);
lean_closure_set(v___f_3646_, 13, v_heq_3619_);
lean_closure_set(v___f_3646_, 14, v_val_3620_);
lean_closure_set(v___f_3646_, 15, v_tail_3621_);
lean_closure_set(v___f_3646_, 16, v_alts_3633_);
lean_closure_set(v___f_3646_, 17, v___x_3644_);
lean_closure_set(v___f_3646_, 18, v___x_3645_);
lean_closure_set(v___f_3646_, 19, v___x_3624_);
lean_closure_set(v___f_3646_, 20, v___x_3625_);
lean_closure_set(v___f_3646_, 21, v_declName_3626_);
lean_closure_set(v___f_3646_, 22, v_levelParams_3627_);
lean_closure_set(v___f_3646_, 23, v_numIndices_3604_);
lean_closure_set(v___f_3646_, 24, v___x_3628_);
lean_closure_set(v___f_3646_, 25, v___x_3629_);
lean_closure_set(v___f_3646_, 26, v_numParams_3630_);
lean_closure_set(v___f_3646_, 27, v_snd_3631_);
lean_closure_set(v___f_3646_, 28, v___x_3632_);
lean_closure_set(v___f_3646_, 29, v___x_3640_);
v___x_3647_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_3632_, v___x_3640_, v___f_3646_, v___x_3608_, v___x_3608_, v___y_3634_, v___y_3635_, v___y_3636_, v___y_3637_);
return v___x_3647_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5___boxed(lean_object** _args){
lean_object* v_numIndices_3648_ = _args[0];
lean_object* v___x_3649_ = _args[1];
lean_object* v_motive_3650_ = _args[2];
lean_object* v___x_3651_ = _args[3];
lean_object* v___x_3652_ = _args[4];
lean_object* v___x_3653_ = _args[5];
lean_object* v___x_3654_ = _args[6];
lean_object* v_is_3655_ = _args[7];
lean_object* v___x_3656_ = _args[8];
lean_object* v___x_3657_ = _args[9];
lean_object* v___x_3658_ = _args[10];
lean_object* v___x_3659_ = _args[11];
lean_object* v_params_3660_ = _args[12];
lean_object* v___x_3661_ = _args[13];
lean_object* v___x_3662_ = _args[14];
lean_object* v_heq_3663_ = _args[15];
lean_object* v_val_3664_ = _args[16];
lean_object* v_tail_3665_ = _args[17];
lean_object* v_sz_3666_ = _args[18];
lean_object* v___x_3667_ = _args[19];
lean_object* v___x_3668_ = _args[20];
lean_object* v___x_3669_ = _args[21];
lean_object* v_declName_3670_ = _args[22];
lean_object* v_levelParams_3671_ = _args[23];
lean_object* v___x_3672_ = _args[24];
lean_object* v___x_3673_ = _args[25];
lean_object* v_numParams_3674_ = _args[26];
lean_object* v_snd_3675_ = _args[27];
lean_object* v___x_3676_ = _args[28];
lean_object* v_alts_3677_ = _args[29];
lean_object* v___y_3678_ = _args[30];
lean_object* v___y_3679_ = _args[31];
lean_object* v___y_3680_ = _args[32];
lean_object* v___y_3681_ = _args[33];
lean_object* v___y_3682_ = _args[34];
_start:
{
uint8_t v___x_15293__boxed_3683_; uint8_t v___x_15294__boxed_3684_; uint8_t v___x_15295__boxed_3685_; size_t v_sz_boxed_3686_; size_t v___x_15304__boxed_3687_; lean_object* v_res_3688_; 
v___x_15293__boxed_3683_ = lean_unbox(v___x_3652_);
v___x_15294__boxed_3684_ = lean_unbox(v___x_3653_);
v___x_15295__boxed_3685_ = lean_unbox(v___x_3654_);
v_sz_boxed_3686_ = lean_unbox_usize(v_sz_3666_);
lean_dec(v_sz_3666_);
v___x_15304__boxed_3687_ = lean_unbox_usize(v___x_3667_);
lean_dec(v___x_3667_);
v_res_3688_ = l_Lean_mkCasesOnSameCtor___lam__5(v_numIndices_3648_, v___x_3649_, v_motive_3650_, v___x_3651_, v___x_15293__boxed_3683_, v___x_15294__boxed_3684_, v___x_15295__boxed_3685_, v_is_3655_, v___x_3656_, v___x_3657_, v___x_3658_, v___x_3659_, v_params_3660_, v___x_3661_, v___x_3662_, v_heq_3663_, v_val_3664_, v_tail_3665_, v_sz_boxed_3686_, v___x_15304__boxed_3687_, v___x_3668_, v___x_3669_, v_declName_3670_, v_levelParams_3671_, v___x_3672_, v___x_3673_, v_numParams_3674_, v_snd_3675_, v___x_3676_, v_alts_3677_, v___y_3678_, v___y_3679_, v___y_3680_, v___y_3681_);
lean_dec(v___y_3681_);
lean_dec_ref(v___y_3680_);
lean_dec(v___y_3679_);
lean_dec_ref(v___y_3678_);
lean_dec(v___x_3649_);
return v_res_3688_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed(lean_object* v_acc_3689_, lean_object* v_declInfos_3690_, lean_object* v_k_3691_, lean_object* v_kind_3692_, lean_object* v_x_3693_, lean_object* v___y_3694_, lean_object* v___y_3695_, lean_object* v___y_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_){
_start:
{
uint8_t v_kind_boxed_3699_; lean_object* v_res_3700_; 
v_kind_boxed_3699_ = lean_unbox(v_kind_3692_);
v_res_3700_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(v_acc_3689_, v_declInfos_3690_, v_k_3691_, v_kind_boxed_3699_, v_x_3693_, v___y_3694_, v___y_3695_, v___y_3696_, v___y_3697_);
lean_dec(v___y_3697_);
lean_dec_ref(v___y_3696_);
lean_dec(v___y_3695_);
lean_dec_ref(v___y_3694_);
return v_res_3700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(lean_object* v_declInfos_3701_, lean_object* v_k_3702_, uint8_t v_kind_3703_, lean_object* v_acc_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_){
_start:
{
lean_object* v___x_3710_; lean_object* v_toApplicative_3711_; lean_object* v_toFunctor_3712_; lean_object* v_toSeq_3713_; lean_object* v_toSeqLeft_3714_; lean_object* v_toSeqRight_3715_; lean_object* v___f_3716_; lean_object* v___f_3717_; lean_object* v___f_3718_; lean_object* v___f_3719_; lean_object* v___x_3720_; lean_object* v___f_3721_; lean_object* v___f_3722_; lean_object* v___f_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v_toApplicative_3727_; lean_object* v___x_3729_; uint8_t v_isShared_3730_; uint8_t v_isSharedCheck_3785_; 
v___x_3710_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1);
v_toApplicative_3711_ = lean_ctor_get(v___x_3710_, 0);
v_toFunctor_3712_ = lean_ctor_get(v_toApplicative_3711_, 0);
v_toSeq_3713_ = lean_ctor_get(v_toApplicative_3711_, 2);
v_toSeqLeft_3714_ = lean_ctor_get(v_toApplicative_3711_, 3);
v_toSeqRight_3715_ = lean_ctor_get(v_toApplicative_3711_, 4);
v___f_3716_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2));
v___f_3717_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3));
lean_inc_ref_n(v_toFunctor_3712_, 2);
v___f_3718_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3718_, 0, v_toFunctor_3712_);
v___f_3719_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3719_, 0, v_toFunctor_3712_);
v___x_3720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3720_, 0, v___f_3718_);
lean_ctor_set(v___x_3720_, 1, v___f_3719_);
lean_inc(v_toSeqRight_3715_);
v___f_3721_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3721_, 0, v_toSeqRight_3715_);
lean_inc(v_toSeqLeft_3714_);
v___f_3722_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3722_, 0, v_toSeqLeft_3714_);
lean_inc(v_toSeq_3713_);
v___f_3723_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3723_, 0, v_toSeq_3713_);
v___x_3724_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3724_, 0, v___x_3720_);
lean_ctor_set(v___x_3724_, 1, v___f_3716_);
lean_ctor_set(v___x_3724_, 2, v___f_3723_);
lean_ctor_set(v___x_3724_, 3, v___f_3722_);
lean_ctor_set(v___x_3724_, 4, v___f_3721_);
v___x_3725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3725_, 0, v___x_3724_);
lean_ctor_set(v___x_3725_, 1, v___f_3717_);
v___x_3726_ = l_StateRefT_x27_instMonad___redArg(v___x_3725_);
v_toApplicative_3727_ = lean_ctor_get(v___x_3726_, 0);
v_isSharedCheck_3785_ = !lean_is_exclusive(v___x_3726_);
if (v_isSharedCheck_3785_ == 0)
{
lean_object* v_unused_3786_; 
v_unused_3786_ = lean_ctor_get(v___x_3726_, 1);
lean_dec(v_unused_3786_);
v___x_3729_ = v___x_3726_;
v_isShared_3730_ = v_isSharedCheck_3785_;
goto v_resetjp_3728_;
}
else
{
lean_inc(v_toApplicative_3727_);
lean_dec(v___x_3726_);
v___x_3729_ = lean_box(0);
v_isShared_3730_ = v_isSharedCheck_3785_;
goto v_resetjp_3728_;
}
v_resetjp_3728_:
{
lean_object* v_toFunctor_3731_; lean_object* v_toSeq_3732_; lean_object* v_toSeqLeft_3733_; lean_object* v_toSeqRight_3734_; lean_object* v___x_3736_; uint8_t v_isShared_3737_; uint8_t v_isSharedCheck_3783_; 
v_toFunctor_3731_ = lean_ctor_get(v_toApplicative_3727_, 0);
v_toSeq_3732_ = lean_ctor_get(v_toApplicative_3727_, 2);
v_toSeqLeft_3733_ = lean_ctor_get(v_toApplicative_3727_, 3);
v_toSeqRight_3734_ = lean_ctor_get(v_toApplicative_3727_, 4);
v_isSharedCheck_3783_ = !lean_is_exclusive(v_toApplicative_3727_);
if (v_isSharedCheck_3783_ == 0)
{
lean_object* v_unused_3784_; 
v_unused_3784_ = lean_ctor_get(v_toApplicative_3727_, 1);
lean_dec(v_unused_3784_);
v___x_3736_ = v_toApplicative_3727_;
v_isShared_3737_ = v_isSharedCheck_3783_;
goto v_resetjp_3735_;
}
else
{
lean_inc(v_toSeqRight_3734_);
lean_inc(v_toSeqLeft_3733_);
lean_inc(v_toSeq_3732_);
lean_inc(v_toFunctor_3731_);
lean_dec(v_toApplicative_3727_);
v___x_3736_ = lean_box(0);
v_isShared_3737_ = v_isSharedCheck_3783_;
goto v_resetjp_3735_;
}
v_resetjp_3735_:
{
lean_object* v___f_3738_; lean_object* v___f_3739_; lean_object* v___f_3740_; lean_object* v___f_3741_; lean_object* v___x_3742_; lean_object* v___f_3743_; lean_object* v___f_3744_; lean_object* v___f_3745_; lean_object* v___x_3747_; 
v___f_3738_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4));
v___f_3739_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5));
lean_inc_ref(v_toFunctor_3731_);
v___f_3740_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3740_, 0, v_toFunctor_3731_);
v___f_3741_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3741_, 0, v_toFunctor_3731_);
v___x_3742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3742_, 0, v___f_3740_);
lean_ctor_set(v___x_3742_, 1, v___f_3741_);
v___f_3743_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3743_, 0, v_toSeqRight_3734_);
v___f_3744_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3744_, 0, v_toSeqLeft_3733_);
v___f_3745_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3745_, 0, v_toSeq_3732_);
if (v_isShared_3737_ == 0)
{
lean_ctor_set(v___x_3736_, 4, v___f_3743_);
lean_ctor_set(v___x_3736_, 3, v___f_3744_);
lean_ctor_set(v___x_3736_, 2, v___f_3745_);
lean_ctor_set(v___x_3736_, 1, v___f_3738_);
lean_ctor_set(v___x_3736_, 0, v___x_3742_);
v___x_3747_ = v___x_3736_;
goto v_reusejp_3746_;
}
else
{
lean_object* v_reuseFailAlloc_3782_; 
v_reuseFailAlloc_3782_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3782_, 0, v___x_3742_);
lean_ctor_set(v_reuseFailAlloc_3782_, 1, v___f_3738_);
lean_ctor_set(v_reuseFailAlloc_3782_, 2, v___f_3745_);
lean_ctor_set(v_reuseFailAlloc_3782_, 3, v___f_3744_);
lean_ctor_set(v_reuseFailAlloc_3782_, 4, v___f_3743_);
v___x_3747_ = v_reuseFailAlloc_3782_;
goto v_reusejp_3746_;
}
v_reusejp_3746_:
{
lean_object* v___x_3749_; 
if (v_isShared_3730_ == 0)
{
lean_ctor_set(v___x_3729_, 1, v___f_3739_);
lean_ctor_set(v___x_3729_, 0, v___x_3747_);
v___x_3749_ = v___x_3729_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v___x_3747_);
lean_ctor_set(v_reuseFailAlloc_3781_, 1, v___f_3739_);
v___x_3749_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; uint8_t v___x_3752_; 
v___x_3750_ = lean_array_get_size(v_acc_3704_);
v___x_3751_ = lean_array_get_size(v_declInfos_3701_);
v___x_3752_ = lean_nat_dec_lt(v___x_3750_, v___x_3751_);
if (v___x_3752_ == 0)
{
lean_object* v___x_3753_; 
lean_dec_ref(v___x_3749_);
lean_dec_ref(v_declInfos_3701_);
lean_inc(v___y_3708_);
lean_inc_ref(v___y_3707_);
lean_inc(v___y_3706_);
lean_inc_ref(v___y_3705_);
v___x_3753_ = lean_apply_6(v_k_3702_, v_acc_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, lean_box(0));
return v___x_3753_;
}
else
{
lean_object* v___x_3754_; uint8_t v___x_3755_; lean_object* v___x_3756_; lean_object* v___f_3757_; lean_object* v___f_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v_snd_3763_; lean_object* v_fst_3764_; lean_object* v_fst_3765_; lean_object* v_snd_3766_; lean_object* v___x_3767_; lean_object* v___f_3768_; lean_object* v___x_3769_; 
v___x_3754_ = lean_box(0);
v___x_3755_ = 0;
v___x_3756_ = l_Lean_instInhabitedExpr;
v___f_3757_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3757_, 0, v___x_3749_);
lean_closure_set(v___f_3757_, 1, v___x_3756_);
v___f_3758_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3758_, 0, v___f_3757_);
v___x_3759_ = lean_box(v___x_3755_);
v___x_3760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3760_, 0, v___x_3759_);
lean_ctor_set(v___x_3760_, 1, v___f_3758_);
v___x_3761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3761_, 0, v___x_3754_);
lean_ctor_set(v___x_3761_, 1, v___x_3760_);
v___x_3762_ = lean_array_get(v___x_3761_, v_declInfos_3701_, v___x_3750_);
lean_dec_ref_known(v___x_3761_, 2);
v_snd_3763_ = lean_ctor_get(v___x_3762_, 1);
lean_inc(v_snd_3763_);
v_fst_3764_ = lean_ctor_get(v___x_3762_, 0);
lean_inc(v_fst_3764_);
lean_dec(v___x_3762_);
v_fst_3765_ = lean_ctor_get(v_snd_3763_, 0);
lean_inc(v_fst_3765_);
v_snd_3766_ = lean_ctor_get(v_snd_3763_, 1);
lean_inc(v_snd_3766_);
lean_dec(v_snd_3763_);
v___x_3767_ = lean_box(v_kind_3703_);
lean_inc_ref(v_acc_3704_);
v___f_3768_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3768_, 0, v_acc_3704_);
lean_closure_set(v___f_3768_, 1, v_declInfos_3701_);
lean_closure_set(v___f_3768_, 2, v_k_3702_);
lean_closure_set(v___f_3768_, 3, v___x_3767_);
lean_inc(v___y_3708_);
lean_inc_ref(v___y_3707_);
lean_inc(v___y_3706_);
lean_inc_ref(v___y_3705_);
v___x_3769_ = lean_apply_6(v_snd_3766_, v_acc_3704_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_, lean_box(0));
if (lean_ptr_tag(v___x_3769_) == 0)
{
lean_object* v_a_3770_; uint8_t v___x_3771_; lean_object* v___x_3772_; 
v_a_3770_ = lean_ctor_get(v___x_3769_, 0);
lean_inc(v_a_3770_);
lean_dec_ref_known(v___x_3769_, 1);
v___x_3771_ = lean_unbox(v_fst_3765_);
lean_dec(v_fst_3765_);
v___x_3772_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_fst_3764_, v___x_3771_, v_a_3770_, v___f_3768_, v_kind_3703_, v___y_3705_, v___y_3706_, v___y_3707_, v___y_3708_);
return v___x_3772_;
}
else
{
lean_object* v_a_3773_; lean_object* v___x_3775_; uint8_t v_isShared_3776_; uint8_t v_isSharedCheck_3780_; 
lean_dec_ref(v___f_3768_);
lean_dec(v_fst_3765_);
lean_dec(v_fst_3764_);
v_a_3773_ = lean_ctor_get(v___x_3769_, 0);
v_isSharedCheck_3780_ = !lean_is_exclusive(v___x_3769_);
if (v_isSharedCheck_3780_ == 0)
{
v___x_3775_ = v___x_3769_;
v_isShared_3776_ = v_isSharedCheck_3780_;
goto v_resetjp_3774_;
}
else
{
lean_inc(v_a_3773_);
lean_dec(v___x_3769_);
v___x_3775_ = lean_box(0);
v_isShared_3776_ = v_isSharedCheck_3780_;
goto v_resetjp_3774_;
}
v_resetjp_3774_:
{
lean_object* v___x_3778_; 
if (v_isShared_3776_ == 0)
{
v___x_3778_ = v___x_3775_;
goto v_reusejp_3777_;
}
else
{
lean_object* v_reuseFailAlloc_3779_; 
v_reuseFailAlloc_3779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3779_, 0, v_a_3773_);
v___x_3778_ = v_reuseFailAlloc_3779_;
goto v_reusejp_3777_;
}
v_reusejp_3777_:
{
return v___x_3778_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(lean_object* v_acc_3787_, lean_object* v_declInfos_3788_, lean_object* v_k_3789_, uint8_t v_kind_3790_, lean_object* v_x_3791_, lean_object* v___y_3792_, lean_object* v___y_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_){
_start:
{
lean_object* v___x_3797_; lean_object* v___x_3798_; 
v___x_3797_ = lean_array_push(v_acc_3787_, v_x_3791_);
v___x_3798_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3788_, v_k_3789_, v_kind_3790_, v___x_3797_, v___y_3792_, v___y_3793_, v___y_3794_, v___y_3795_);
return v___x_3798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___boxed(lean_object* v_declInfos_3799_, lean_object* v_k_3800_, lean_object* v_kind_3801_, lean_object* v_acc_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_){
_start:
{
uint8_t v_kind_boxed_3808_; lean_object* v_res_3809_; 
v_kind_boxed_3808_ = lean_unbox(v_kind_3801_);
v_res_3809_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3799_, v_k_3800_, v_kind_boxed_3808_, v_acc_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
lean_dec(v___y_3806_);
lean_dec_ref(v___y_3805_);
lean_dec(v___y_3804_);
lean_dec_ref(v___y_3803_);
return v_res_3809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(lean_object* v_declInfos_3810_, lean_object* v_k_3811_, uint8_t v_kind_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_){
_start:
{
lean_object* v___x_3818_; lean_object* v___x_3819_; 
v___x_3818_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5));
v___x_3819_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3810_, v_k_3811_, v_kind_3812_, v___x_3818_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_);
return v___x_3819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5___boxed(lean_object* v_declInfos_3820_, lean_object* v_k_3821_, lean_object* v_kind_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_){
_start:
{
uint8_t v_kind_boxed_3828_; lean_object* v_res_3829_; 
v_kind_boxed_3828_ = lean_unbox(v_kind_3822_);
v_res_3829_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(v_declInfos_3820_, v_k_3821_, v_kind_boxed_3828_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_);
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3825_);
lean_dec(v___y_3824_);
lean_dec_ref(v___y_3823_);
return v_res_3829_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(lean_object* v_declInfos_3830_, lean_object* v_k_3831_, uint8_t v_kind_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_){
_start:
{
size_t v_sz_3838_; size_t v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; 
v_sz_3838_ = lean_array_size(v_declInfos_3830_);
v___x_3839_ = ((size_t)0ULL);
v___x_3840_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_3838_, v___x_3839_, v_declInfos_3830_);
v___x_3841_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(v___x_3840_, v_k_3831_, v_kind_3832_, v___y_3833_, v___y_3834_, v___y_3835_, v___y_3836_);
return v___x_3841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4___boxed(lean_object* v_declInfos_3842_, lean_object* v_k_3843_, lean_object* v_kind_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_){
_start:
{
uint8_t v_kind_boxed_3850_; lean_object* v_res_3851_; 
v_kind_boxed_3850_ = lean_unbox(v_kind_3844_);
v_res_3851_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(v_declInfos_3842_, v_k_3843_, v_kind_boxed_3850_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
lean_dec(v___y_3848_);
lean_dec_ref(v___y_3847_);
lean_dec(v___y_3846_);
lean_dec_ref(v___y_3845_);
return v_res_3851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(lean_object* v_declInfos_3852_, lean_object* v_k_3853_, uint8_t v_kind_3854_, lean_object* v___y_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_){
_start:
{
size_t v_sz_3860_; size_t v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; 
v_sz_3860_ = lean_array_size(v_declInfos_3852_);
v___x_3861_ = ((size_t)0ULL);
v___x_3862_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_3860_, v___x_3861_, v_declInfos_3852_);
v___x_3863_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(v___x_3862_, v_k_3853_, v_kind_3854_, v___y_3855_, v___y_3856_, v___y_3857_, v___y_3858_);
return v___x_3863_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4___boxed(lean_object* v_declInfos_3864_, lean_object* v_k_3865_, lean_object* v_kind_3866_, lean_object* v___y_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_){
_start:
{
uint8_t v_kind_boxed_3872_; lean_object* v_res_3873_; 
v_kind_boxed_3872_ = lean_unbox(v_kind_3866_);
v_res_3873_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(v_declInfos_3864_, v_k_3865_, v_kind_boxed_3872_, v___y_3867_, v___y_3868_, v___y_3869_, v___y_3870_);
lean_dec(v___y_3870_);
lean_dec_ref(v___y_3869_);
lean_dec(v___y_3868_);
lean_dec_ref(v___y_3867_);
return v_res_3873_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; 
v___x_3876_ = lean_box(0);
v___x_3877_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0));
v___x_3878_ = l_Lean_mkConst(v___x_3877_, v___x_3876_);
return v___x_3878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(lean_object* v___x_3879_, lean_object* v_v_3880_, lean_object* v___x_3881_, lean_object* v___x_3882_, lean_object* v___x_3883_, lean_object* v_motive_3884_, uint8_t v___x_3885_, uint8_t v___x_3886_, uint8_t v___x_3887_, lean_object* v_zs12_3888_, lean_object* v_is_3889_, lean_object* v_fields1_3890_, lean_object* v_fields2_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_){
_start:
{
lean_object* v___y_3898_; lean_object* v___y_3899_; lean_object* v_e_3907_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; 
lean_inc_ref(v___x_3883_);
v___x_3917_ = l_Lean_mkAppN(v___x_3883_, v_fields1_3890_);
v___x_3918_ = l_Lean_mkAppN(v___x_3883_, v_fields2_3891_);
lean_inc(v___x_3881_);
v___x_3919_ = l_Lean_mkNatLit(v___x_3881_);
v___x_3920_ = l_Lean_Meta_mkEqRefl(v___x_3919_, v___y_3892_, v___y_3893_, v___y_3894_, v___y_3895_);
if (lean_ptr_tag(v___x_3920_) == 0)
{
lean_object* v_a_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; 
v_a_3921_ = lean_ctor_get(v___x_3920_, 0);
lean_inc(v_a_3921_);
lean_dec_ref_known(v___x_3920_, 1);
v___x_3922_ = lean_unsigned_to_nat(3u);
v___x_3923_ = lean_mk_empty_array_with_capacity(v___x_3922_);
v___x_3924_ = lean_array_push(v___x_3923_, v___x_3917_);
v___x_3925_ = lean_array_push(v___x_3924_, v___x_3918_);
v___x_3926_ = lean_array_push(v___x_3925_, v_a_3921_);
v___x_3927_ = l_Array_append___redArg(v_is_3889_, v___x_3926_);
lean_dec_ref(v___x_3926_);
v___x_3928_ = l_Lean_mkAppN(v_motive_3884_, v___x_3927_);
lean_dec_ref(v___x_3927_);
v___x_3929_ = l_Lean_Meta_mkForallFVars(v_zs12_3888_, v___x_3928_, v___x_3885_, v___x_3886_, v___x_3886_, v___x_3887_, v___y_3892_, v___y_3893_, v___y_3894_, v___y_3895_);
if (lean_ptr_tag(v___x_3929_) == 0)
{
lean_object* v_a_3930_; lean_object* v___x_3931_; uint8_t v___x_3932_; 
v_a_3930_ = lean_ctor_get(v___x_3929_, 0);
lean_inc(v_a_3930_);
lean_dec_ref_known(v___x_3929_, 1);
v___x_3931_ = lean_array_get_size(v_zs12_3888_);
v___x_3932_ = lean_nat_dec_eq(v___x_3931_, v___x_3879_);
if (v___x_3932_ == 0)
{
v_e_3907_ = v_a_3930_;
goto v___jp_3906_;
}
else
{
lean_object* v___x_3933_; lean_object* v___x_3934_; 
v___x_3933_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1);
v___x_3934_ = l_Lean_mkArrow(v___x_3933_, v_a_3930_, v___y_3894_, v___y_3895_);
if (lean_ptr_tag(v___x_3934_) == 0)
{
lean_object* v_a_3935_; 
v_a_3935_ = lean_ctor_get(v___x_3934_, 0);
lean_inc(v_a_3935_);
lean_dec_ref_known(v___x_3934_, 1);
v_e_3907_ = v_a_3935_;
goto v___jp_3906_;
}
else
{
lean_object* v_a_3936_; lean_object* v___x_3938_; uint8_t v_isShared_3939_; uint8_t v_isSharedCheck_3943_; 
lean_dec(v___x_3881_);
lean_dec(v_v_3880_);
lean_dec(v___x_3879_);
v_a_3936_ = lean_ctor_get(v___x_3934_, 0);
v_isSharedCheck_3943_ = !lean_is_exclusive(v___x_3934_);
if (v_isSharedCheck_3943_ == 0)
{
v___x_3938_ = v___x_3934_;
v_isShared_3939_ = v_isSharedCheck_3943_;
goto v_resetjp_3937_;
}
else
{
lean_inc(v_a_3936_);
lean_dec(v___x_3934_);
v___x_3938_ = lean_box(0);
v_isShared_3939_ = v_isSharedCheck_3943_;
goto v_resetjp_3937_;
}
v_resetjp_3937_:
{
lean_object* v___x_3941_; 
if (v_isShared_3939_ == 0)
{
v___x_3941_ = v___x_3938_;
goto v_reusejp_3940_;
}
else
{
lean_object* v_reuseFailAlloc_3942_; 
v_reuseFailAlloc_3942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3942_, 0, v_a_3936_);
v___x_3941_ = v_reuseFailAlloc_3942_;
goto v_reusejp_3940_;
}
v_reusejp_3940_:
{
return v___x_3941_;
}
}
}
}
}
else
{
lean_object* v_a_3944_; lean_object* v___x_3946_; uint8_t v_isShared_3947_; uint8_t v_isSharedCheck_3951_; 
lean_dec(v___x_3881_);
lean_dec(v_v_3880_);
lean_dec(v___x_3879_);
v_a_3944_ = lean_ctor_get(v___x_3929_, 0);
v_isSharedCheck_3951_ = !lean_is_exclusive(v___x_3929_);
if (v_isSharedCheck_3951_ == 0)
{
v___x_3946_ = v___x_3929_;
v_isShared_3947_ = v_isSharedCheck_3951_;
goto v_resetjp_3945_;
}
else
{
lean_inc(v_a_3944_);
lean_dec(v___x_3929_);
v___x_3946_ = lean_box(0);
v_isShared_3947_ = v_isSharedCheck_3951_;
goto v_resetjp_3945_;
}
v_resetjp_3945_:
{
lean_object* v___x_3949_; 
if (v_isShared_3947_ == 0)
{
v___x_3949_ = v___x_3946_;
goto v_reusejp_3948_;
}
else
{
lean_object* v_reuseFailAlloc_3950_; 
v_reuseFailAlloc_3950_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3950_, 0, v_a_3944_);
v___x_3949_ = v_reuseFailAlloc_3950_;
goto v_reusejp_3948_;
}
v_reusejp_3948_:
{
return v___x_3949_;
}
}
}
}
else
{
lean_object* v_a_3952_; lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_3959_; 
lean_dec_ref(v___x_3918_);
lean_dec_ref(v___x_3917_);
lean_dec_ref(v_is_3889_);
lean_dec_ref(v_motive_3884_);
lean_dec(v___x_3881_);
lean_dec(v_v_3880_);
lean_dec(v___x_3879_);
v_a_3952_ = lean_ctor_get(v___x_3920_, 0);
v_isSharedCheck_3959_ = !lean_is_exclusive(v___x_3920_);
if (v_isSharedCheck_3959_ == 0)
{
v___x_3954_ = v___x_3920_;
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
else
{
lean_inc(v_a_3952_);
lean_dec(v___x_3920_);
v___x_3954_ = lean_box(0);
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
v_resetjp_3953_:
{
lean_object* v___x_3957_; 
if (v_isShared_3955_ == 0)
{
v___x_3957_ = v___x_3954_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v_a_3952_);
v___x_3957_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
return v___x_3957_;
}
}
}
v___jp_3897_:
{
lean_object* v___x_3900_; uint8_t v___x_3901_; lean_object* v___x_3902_; lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; 
v___x_3900_ = lean_array_get_size(v_zs12_3888_);
v___x_3901_ = lean_nat_dec_eq(v___x_3900_, v___x_3879_);
v___x_3902_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3902_, 0, v___x_3900_);
lean_ctor_set(v___x_3902_, 1, v___x_3879_);
lean_ctor_set_uint8(v___x_3902_, sizeof(void*)*2, v___x_3901_);
v___x_3903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3903_, 0, v___y_3899_);
lean_ctor_set(v___x_3903_, 1, v___y_3898_);
v___x_3904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3903_);
lean_ctor_set(v___x_3904_, 1, v___x_3902_);
v___x_3905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3905_, 0, v___x_3904_);
return v___x_3905_;
}
v___jp_3906_:
{
if (lean_obj_tag(v_v_3880_) == 1)
{
lean_object* v_str_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
lean_dec(v___x_3881_);
v_str_3908_ = lean_ctor_get(v_v_3880_, 1);
lean_inc_ref(v_str_3908_);
lean_dec_ref_known(v_v_3880_, 2);
v___x_3909_ = lean_box(0);
v___x_3910_ = l_Lean_Name_str___override(v___x_3909_, v_str_3908_);
v___y_3898_ = v_e_3907_;
v___y_3899_ = v___x_3910_;
goto v___jp_3897_;
}
else
{
lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; 
lean_dec(v_v_3880_);
v___x_3911_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0));
v___x_3912_ = lean_nat_add(v___x_3881_, v___x_3882_);
lean_dec(v___x_3881_);
v___x_3913_ = l_Nat_reprFast(v___x_3912_);
lean_dec(v___x_3912_);
v___x_3914_ = lean_string_append(v___x_3911_, v___x_3913_);
lean_dec_ref(v___x_3913_);
v___x_3915_ = lean_box(0);
v___x_3916_ = l_Lean_Name_str___override(v___x_3915_, v___x_3914_);
v___y_3898_ = v_e_3907_;
v___y_3899_ = v___x_3916_;
goto v___jp_3897_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_3960_ = _args[0];
lean_object* v_v_3961_ = _args[1];
lean_object* v___x_3962_ = _args[2];
lean_object* v___x_3963_ = _args[3];
lean_object* v___x_3964_ = _args[4];
lean_object* v_motive_3965_ = _args[5];
lean_object* v___x_3966_ = _args[6];
lean_object* v___x_3967_ = _args[7];
lean_object* v___x_3968_ = _args[8];
lean_object* v_zs12_3969_ = _args[9];
lean_object* v_is_3970_ = _args[10];
lean_object* v_fields1_3971_ = _args[11];
lean_object* v_fields2_3972_ = _args[12];
lean_object* v___y_3973_ = _args[13];
lean_object* v___y_3974_ = _args[14];
lean_object* v___y_3975_ = _args[15];
lean_object* v___y_3976_ = _args[16];
lean_object* v___y_3977_ = _args[17];
_start:
{
uint8_t v___x_15640__boxed_3978_; uint8_t v___x_15641__boxed_3979_; uint8_t v___x_15642__boxed_3980_; lean_object* v_res_3981_; 
v___x_15640__boxed_3978_ = lean_unbox(v___x_3966_);
v___x_15641__boxed_3979_ = lean_unbox(v___x_3967_);
v___x_15642__boxed_3980_ = lean_unbox(v___x_3968_);
v_res_3981_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(v___x_3960_, v_v_3961_, v___x_3962_, v___x_3963_, v___x_3964_, v_motive_3965_, v___x_15640__boxed_3978_, v___x_15641__boxed_3979_, v___x_15642__boxed_3980_, v_zs12_3969_, v_is_3970_, v_fields1_3971_, v_fields2_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_);
lean_dec(v___y_3976_);
lean_dec_ref(v___y_3975_);
lean_dec(v___y_3974_);
lean_dec_ref(v___y_3973_);
lean_dec_ref(v_fields2_3972_);
lean_dec_ref(v_fields1_3971_);
lean_dec_ref(v_zs12_3969_);
lean_dec(v___x_3963_);
return v_res_3981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(lean_object* v_tail_3982_, lean_object* v_params_3983_, lean_object* v_motive_3984_, size_t v_sz_3985_, size_t v_i_3986_, lean_object* v_bs_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_){
_start:
{
uint8_t v___x_3993_; 
v___x_3993_ = lean_usize_dec_lt(v_i_3986_, v_sz_3985_);
if (v___x_3993_ == 0)
{
lean_object* v___x_3994_; 
lean_dec_ref(v_motive_3984_);
lean_dec(v_tail_3982_);
v___x_3994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3994_, 0, v_bs_3987_);
return v___x_3994_;
}
else
{
lean_object* v___x_3995_; lean_object* v___x_3996_; uint8_t v___x_3997_; uint8_t v___x_3998_; lean_object* v_xs_3999_; lean_object* v_v_4000_; lean_object* v_bs_x27_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___f_4008_; lean_object* v___x_4009_; 
v___x_3995_ = lean_unsigned_to_nat(0u);
v___x_3996_ = lean_unsigned_to_nat(1u);
v___x_3997_ = 0;
v___x_3998_ = 1;
v_xs_3999_ = lean_ensure_exclusive_array(v_bs_3987_);
v_v_4000_ = lean_array_uget_borrowed(v_xs_3999_, v_i_3986_);
v_bs_x27_4001_ = lean_array_uset_exclusive_no_dec(v_xs_3999_, v_i_3986_, v___x_3995_);
v___x_4002_ = lean_usize_to_nat(v_i_3986_);
lean_inc(v_tail_3982_);
lean_inc(v_v_4000_);
v___x_4003_ = l_Lean_mkConst(v_v_4000_, v_tail_3982_);
v___x_4004_ = l_Lean_mkAppN(v___x_4003_, v_params_3983_);
v___x_4005_ = lean_box(v___x_3997_);
v___x_4006_ = lean_box(v___x_3993_);
v___x_4007_ = lean_box(v___x_3998_);
lean_inc_ref(v_motive_3984_);
lean_inc_ref(v___x_4004_);
v___f_4008_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed), 18, 9);
lean_closure_set(v___f_4008_, 0, v___x_3995_);
lean_closure_set(v___f_4008_, 1, v_v_4000_);
lean_closure_set(v___f_4008_, 2, v___x_4002_);
lean_closure_set(v___f_4008_, 3, v___x_3996_);
lean_closure_set(v___f_4008_, 4, v___x_4004_);
lean_closure_set(v___f_4008_, 5, v_motive_3984_);
lean_closure_set(v___f_4008_, 6, v___x_4005_);
lean_closure_set(v___f_4008_, 7, v___x_4006_);
lean_closure_set(v___f_4008_, 8, v___x_4007_);
v___x_4009_ = l_Lean_Meta_withSharedCtorIndices___redArg(v___x_4004_, v___f_4008_, v___y_3988_, v___y_3989_, v___y_3990_, v___y_3991_);
if (lean_ptr_tag(v___x_4009_) == 0)
{
lean_object* v_a_4010_; size_t v___x_4011_; size_t v___x_4012_; lean_object* v___x_4013_; 
v_a_4010_ = lean_ctor_get(v___x_4009_, 0);
lean_inc(v_a_4010_);
lean_dec_ref_known(v___x_4009_, 1);
v___x_4011_ = ((size_t)1ULL);
v___x_4012_ = lean_usize_add(v_i_3986_, v___x_4011_);
v___x_4013_ = lean_array_uset(v_bs_x27_4001_, v_i_3986_, v_a_4010_);
v_i_3986_ = v___x_4012_;
v_bs_3987_ = v___x_4013_;
goto _start;
}
else
{
lean_object* v_a_4015_; lean_object* v___x_4017_; uint8_t v_isShared_4018_; uint8_t v_isSharedCheck_4022_; 
lean_dec_ref(v_bs_x27_4001_);
lean_dec_ref(v_motive_3984_);
lean_dec(v_tail_3982_);
v_a_4015_ = lean_ctor_get(v___x_4009_, 0);
v_isSharedCheck_4022_ = !lean_is_exclusive(v___x_4009_);
if (v_isSharedCheck_4022_ == 0)
{
v___x_4017_ = v___x_4009_;
v_isShared_4018_ = v_isSharedCheck_4022_;
goto v_resetjp_4016_;
}
else
{
lean_inc(v_a_4015_);
lean_dec(v___x_4009_);
v___x_4017_ = lean_box(0);
v_isShared_4018_ = v_isSharedCheck_4022_;
goto v_resetjp_4016_;
}
v_resetjp_4016_:
{
lean_object* v___x_4020_; 
if (v_isShared_4018_ == 0)
{
v___x_4020_ = v___x_4017_;
goto v_reusejp_4019_;
}
else
{
lean_object* v_reuseFailAlloc_4021_; 
v_reuseFailAlloc_4021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4021_, 0, v_a_4015_);
v___x_4020_ = v_reuseFailAlloc_4021_;
goto v_reusejp_4019_;
}
v_reusejp_4019_:
{
return v___x_4020_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___boxed(lean_object* v_tail_4023_, lean_object* v_params_4024_, lean_object* v_motive_4025_, lean_object* v_sz_4026_, lean_object* v_i_4027_, lean_object* v_bs_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_){
_start:
{
size_t v_sz_boxed_4034_; size_t v_i_boxed_4035_; lean_object* v_res_4036_; 
v_sz_boxed_4034_ = lean_unbox_usize(v_sz_4026_);
lean_dec(v_sz_4026_);
v_i_boxed_4035_ = lean_unbox_usize(v_i_4027_);
lean_dec(v_i_4027_);
v_res_4036_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4023_, v_params_4024_, v_motive_4025_, v_sz_boxed_4034_, v_i_boxed_4035_, v_bs_4028_, v___y_4029_, v___y_4030_, v___y_4031_, v___y_4032_);
lean_dec(v___y_4032_);
lean_dec_ref(v___y_4031_);
lean_dec(v___y_4030_);
lean_dec_ref(v___y_4029_);
lean_dec_ref(v_params_4024_);
return v_res_4036_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6(lean_object* v_ctors_4039_, lean_object* v_tail_4040_, lean_object* v_params_4041_, lean_object* v_numIndices_4042_, lean_object* v___x_4043_, lean_object* v___x_4044_, uint8_t v___x_4045_, uint8_t v___x_4046_, uint8_t v___x_4047_, lean_object* v_is_4048_, lean_object* v___x_4049_, lean_object* v___x_4050_, lean_object* v___x_4051_, lean_object* v___x_4052_, lean_object* v___x_4053_, lean_object* v___x_4054_, lean_object* v_heq_4055_, lean_object* v_val_4056_, lean_object* v___x_4057_, lean_object* v_declName_4058_, lean_object* v_levelParams_4059_, lean_object* v___x_4060_, lean_object* v___x_4061_, lean_object* v_numParams_4062_, lean_object* v___x_4063_, lean_object* v_motive_4064_, lean_object* v___y_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_){
_start:
{
lean_object* v___x_4070_; size_t v_sz_4071_; size_t v___x_4072_; lean_object* v___x_4073_; 
v___x_4070_ = lean_array_mk(v_ctors_4039_);
v_sz_4071_ = lean_array_size(v___x_4070_);
v___x_4072_ = ((size_t)0ULL);
lean_inc_ref(v___x_4070_);
lean_inc_ref(v_motive_4064_);
lean_inc(v_tail_4040_);
v___x_4073_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4040_, v_params_4041_, v_motive_4064_, v_sz_4071_, v___x_4072_, v___x_4070_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_);
if (lean_ptr_tag(v___x_4073_) == 0)
{
lean_object* v_a_4074_; lean_object* v___x_4075_; lean_object* v_fst_4076_; lean_object* v_snd_4077_; lean_object* v___x_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___f_4083_; uint8_t v___x_4084_; lean_object* v___x_4085_; 
v_a_4074_ = lean_ctor_get(v___x_4073_, 0);
lean_inc(v_a_4074_);
lean_dec_ref_known(v___x_4073_, 1);
v___x_4075_ = l_Array_unzip___redArg(v_a_4074_);
lean_dec(v_a_4074_);
v_fst_4076_ = lean_ctor_get(v___x_4075_, 0);
lean_inc(v_fst_4076_);
v_snd_4077_ = lean_ctor_get(v___x_4075_, 1);
lean_inc(v_snd_4077_);
lean_dec_ref(v___x_4075_);
v___x_4078_ = lean_box(v___x_4045_);
v___x_4079_ = lean_box(v___x_4046_);
v___x_4080_ = lean_box(v___x_4047_);
v___x_4081_ = lean_box_usize(v_sz_4071_);
v___x_4082_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1));
v___f_4083_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__5___boxed), 35, 29);
lean_closure_set(v___f_4083_, 0, v_numIndices_4042_);
lean_closure_set(v___f_4083_, 1, v___x_4043_);
lean_closure_set(v___f_4083_, 2, v_motive_4064_);
lean_closure_set(v___f_4083_, 3, v___x_4044_);
lean_closure_set(v___f_4083_, 4, v___x_4078_);
lean_closure_set(v___f_4083_, 5, v___x_4079_);
lean_closure_set(v___f_4083_, 6, v___x_4080_);
lean_closure_set(v___f_4083_, 7, v_is_4048_);
lean_closure_set(v___f_4083_, 8, v___x_4049_);
lean_closure_set(v___f_4083_, 9, v___x_4050_);
lean_closure_set(v___f_4083_, 10, v___x_4051_);
lean_closure_set(v___f_4083_, 11, v___x_4052_);
lean_closure_set(v___f_4083_, 12, v_params_4041_);
lean_closure_set(v___f_4083_, 13, v___x_4053_);
lean_closure_set(v___f_4083_, 14, v___x_4054_);
lean_closure_set(v___f_4083_, 15, v_heq_4055_);
lean_closure_set(v___f_4083_, 16, v_val_4056_);
lean_closure_set(v___f_4083_, 17, v_tail_4040_);
lean_closure_set(v___f_4083_, 18, v___x_4081_);
lean_closure_set(v___f_4083_, 19, v___x_4082_);
lean_closure_set(v___f_4083_, 20, v___x_4070_);
lean_closure_set(v___f_4083_, 21, v___x_4057_);
lean_closure_set(v___f_4083_, 22, v_declName_4058_);
lean_closure_set(v___f_4083_, 23, v_levelParams_4059_);
lean_closure_set(v___f_4083_, 24, v___x_4060_);
lean_closure_set(v___f_4083_, 25, v___x_4061_);
lean_closure_set(v___f_4083_, 26, v_numParams_4062_);
lean_closure_set(v___f_4083_, 27, v_snd_4077_);
lean_closure_set(v___f_4083_, 28, v___x_4063_);
v___x_4084_ = 0;
v___x_4085_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(v_fst_4076_, v___f_4083_, v___x_4084_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_);
return v___x_4085_;
}
else
{
lean_object* v_a_4086_; lean_object* v___x_4088_; uint8_t v_isShared_4089_; uint8_t v_isSharedCheck_4093_; 
lean_dec_ref(v___x_4070_);
lean_dec_ref(v_motive_4064_);
lean_dec_ref(v___x_4063_);
lean_dec(v_numParams_4062_);
lean_dec(v___x_4061_);
lean_dec(v___x_4060_);
lean_dec(v_levelParams_4059_);
lean_dec(v_declName_4058_);
lean_dec_ref(v___x_4057_);
lean_dec_ref(v_val_4056_);
lean_dec_ref(v_heq_4055_);
lean_dec_ref(v___x_4054_);
lean_dec_ref(v___x_4053_);
lean_dec(v___x_4052_);
lean_dec(v___x_4051_);
lean_dec_ref(v___x_4050_);
lean_dec_ref(v___x_4049_);
lean_dec_ref(v_is_4048_);
lean_dec_ref(v___x_4044_);
lean_dec(v___x_4043_);
lean_dec(v_numIndices_4042_);
lean_dec_ref(v_params_4041_);
lean_dec(v_tail_4040_);
v_a_4086_ = lean_ctor_get(v___x_4073_, 0);
v_isSharedCheck_4093_ = !lean_is_exclusive(v___x_4073_);
if (v_isSharedCheck_4093_ == 0)
{
v___x_4088_ = v___x_4073_;
v_isShared_4089_ = v_isSharedCheck_4093_;
goto v_resetjp_4087_;
}
else
{
lean_inc(v_a_4086_);
lean_dec(v___x_4073_);
v___x_4088_ = lean_box(0);
v_isShared_4089_ = v_isSharedCheck_4093_;
goto v_resetjp_4087_;
}
v_resetjp_4087_:
{
lean_object* v___x_4091_; 
if (v_isShared_4089_ == 0)
{
v___x_4091_ = v___x_4088_;
goto v_reusejp_4090_;
}
else
{
lean_object* v_reuseFailAlloc_4092_; 
v_reuseFailAlloc_4092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4092_, 0, v_a_4086_);
v___x_4091_ = v_reuseFailAlloc_4092_;
goto v_reusejp_4090_;
}
v_reusejp_4090_:
{
return v___x_4091_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6___boxed(lean_object** _args){
lean_object* v_ctors_4094_ = _args[0];
lean_object* v_tail_4095_ = _args[1];
lean_object* v_params_4096_ = _args[2];
lean_object* v_numIndices_4097_ = _args[3];
lean_object* v___x_4098_ = _args[4];
lean_object* v___x_4099_ = _args[5];
lean_object* v___x_4100_ = _args[6];
lean_object* v___x_4101_ = _args[7];
lean_object* v___x_4102_ = _args[8];
lean_object* v_is_4103_ = _args[9];
lean_object* v___x_4104_ = _args[10];
lean_object* v___x_4105_ = _args[11];
lean_object* v___x_4106_ = _args[12];
lean_object* v___x_4107_ = _args[13];
lean_object* v___x_4108_ = _args[14];
lean_object* v___x_4109_ = _args[15];
lean_object* v_heq_4110_ = _args[16];
lean_object* v_val_4111_ = _args[17];
lean_object* v___x_4112_ = _args[18];
lean_object* v_declName_4113_ = _args[19];
lean_object* v_levelParams_4114_ = _args[20];
lean_object* v___x_4115_ = _args[21];
lean_object* v___x_4116_ = _args[22];
lean_object* v_numParams_4117_ = _args[23];
lean_object* v___x_4118_ = _args[24];
lean_object* v_motive_4119_ = _args[25];
lean_object* v___y_4120_ = _args[26];
lean_object* v___y_4121_ = _args[27];
lean_object* v___y_4122_ = _args[28];
lean_object* v___y_4123_ = _args[29];
lean_object* v___y_4124_ = _args[30];
_start:
{
uint8_t v___x_15879__boxed_4125_; uint8_t v___x_15880__boxed_4126_; uint8_t v___x_15881__boxed_4127_; lean_object* v_res_4128_; 
v___x_15879__boxed_4125_ = lean_unbox(v___x_4100_);
v___x_15880__boxed_4126_ = lean_unbox(v___x_4101_);
v___x_15881__boxed_4127_ = lean_unbox(v___x_4102_);
v_res_4128_ = l_Lean_mkCasesOnSameCtor___lam__6(v_ctors_4094_, v_tail_4095_, v_params_4096_, v_numIndices_4097_, v___x_4098_, v___x_4099_, v___x_15879__boxed_4125_, v___x_15880__boxed_4126_, v___x_15881__boxed_4127_, v_is_4103_, v___x_4104_, v___x_4105_, v___x_4106_, v___x_4107_, v___x_4108_, v___x_4109_, v_heq_4110_, v_val_4111_, v___x_4112_, v_declName_4113_, v_levelParams_4114_, v___x_4115_, v___x_4116_, v_numParams_4117_, v___x_4118_, v_motive_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_);
lean_dec(v___y_4123_);
lean_dec_ref(v___y_4122_);
lean_dec(v___y_4121_);
lean_dec_ref(v___y_4120_);
return v_res_4128_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7(lean_object* v___x_4129_, lean_object* v___x_4130_, lean_object* v_is_4131_, lean_object* v_head_4132_, lean_object* v_ctors_4133_, lean_object* v_tail_4134_, lean_object* v_params_4135_, lean_object* v_numIndices_4136_, lean_object* v___x_4137_, lean_object* v___x_4138_, lean_object* v___x_4139_, lean_object* v___x_4140_, lean_object* v___x_4141_, lean_object* v_val_4142_, lean_object* v___x_4143_, lean_object* v_declName_4144_, lean_object* v_levelParams_4145_, lean_object* v___x_4146_, lean_object* v_numParams_4147_, lean_object* v___x_4148_, lean_object* v_heq_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_){
_start:
{
lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; uint8_t v___x_4162_; uint8_t v___x_4163_; uint8_t v___x_4164_; lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___f_4168_; lean_object* v___x_4169_; 
v___x_4155_ = lean_unsigned_to_nat(3u);
v___x_4156_ = lean_mk_empty_array_with_capacity(v___x_4155_);
lean_inc_ref(v___x_4129_);
v___x_4157_ = lean_array_push(v___x_4156_, v___x_4129_);
lean_inc_ref(v___x_4130_);
v___x_4158_ = lean_array_push(v___x_4157_, v___x_4130_);
lean_inc_ref(v_heq_4149_);
v___x_4159_ = lean_array_push(v___x_4158_, v_heq_4149_);
lean_inc_ref(v_is_4131_);
v___x_4160_ = l_Array_append___redArg(v_is_4131_, v___x_4159_);
lean_dec_ref(v___x_4159_);
v___x_4161_ = l_Lean_mkSort(v_head_4132_);
v___x_4162_ = 0;
v___x_4163_ = 1;
v___x_4164_ = 1;
v___x_4165_ = lean_box(v___x_4162_);
v___x_4166_ = lean_box(v___x_4163_);
v___x_4167_ = lean_box(v___x_4164_);
lean_inc_ref(v___x_4160_);
v___f_4168_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__6___boxed), 31, 25);
lean_closure_set(v___f_4168_, 0, v_ctors_4133_);
lean_closure_set(v___f_4168_, 1, v_tail_4134_);
lean_closure_set(v___f_4168_, 2, v_params_4135_);
lean_closure_set(v___f_4168_, 3, v_numIndices_4136_);
lean_closure_set(v___f_4168_, 4, v___x_4137_);
lean_closure_set(v___f_4168_, 5, v___x_4160_);
lean_closure_set(v___f_4168_, 6, v___x_4165_);
lean_closure_set(v___f_4168_, 7, v___x_4166_);
lean_closure_set(v___f_4168_, 8, v___x_4167_);
lean_closure_set(v___f_4168_, 9, v_is_4131_);
lean_closure_set(v___f_4168_, 10, v___x_4130_);
lean_closure_set(v___f_4168_, 11, v___x_4129_);
lean_closure_set(v___f_4168_, 12, v___x_4138_);
lean_closure_set(v___f_4168_, 13, v___x_4139_);
lean_closure_set(v___f_4168_, 14, v___x_4140_);
lean_closure_set(v___f_4168_, 15, v___x_4141_);
lean_closure_set(v___f_4168_, 16, v_heq_4149_);
lean_closure_set(v___f_4168_, 17, v_val_4142_);
lean_closure_set(v___f_4168_, 18, v___x_4143_);
lean_closure_set(v___f_4168_, 19, v_declName_4144_);
lean_closure_set(v___f_4168_, 20, v_levelParams_4145_);
lean_closure_set(v___f_4168_, 21, v___x_4155_);
lean_closure_set(v___f_4168_, 22, v___x_4146_);
lean_closure_set(v___f_4168_, 23, v_numParams_4147_);
lean_closure_set(v___f_4168_, 24, v___x_4148_);
v___x_4169_ = l_Lean_Meta_mkForallFVars(v___x_4160_, v___x_4161_, v___x_4162_, v___x_4163_, v___x_4163_, v___x_4164_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_);
lean_dec_ref(v___x_4160_);
if (lean_ptr_tag(v___x_4169_) == 0)
{
lean_object* v_a_4170_; lean_object* v___x_4171_; uint8_t v___x_4172_; lean_object* v___x_4173_; 
v_a_4170_ = lean_ctor_get(v___x_4169_, 0);
lean_inc(v_a_4170_);
lean_dec_ref_known(v___x_4169_, 1);
v___x_4171_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1));
v___x_4172_ = 0;
v___x_4173_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v___x_4171_, v___x_4164_, v_a_4170_, v___f_4168_, v___x_4172_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_);
return v___x_4173_;
}
else
{
lean_object* v_a_4174_; lean_object* v___x_4176_; uint8_t v_isShared_4177_; uint8_t v_isSharedCheck_4181_; 
lean_dec_ref(v___f_4168_);
v_a_4174_ = lean_ctor_get(v___x_4169_, 0);
v_isSharedCheck_4181_ = !lean_is_exclusive(v___x_4169_);
if (v_isSharedCheck_4181_ == 0)
{
v___x_4176_ = v___x_4169_;
v_isShared_4177_ = v_isSharedCheck_4181_;
goto v_resetjp_4175_;
}
else
{
lean_inc(v_a_4174_);
lean_dec(v___x_4169_);
v___x_4176_ = lean_box(0);
v_isShared_4177_ = v_isSharedCheck_4181_;
goto v_resetjp_4175_;
}
v_resetjp_4175_:
{
lean_object* v___x_4179_; 
if (v_isShared_4177_ == 0)
{
v___x_4179_ = v___x_4176_;
goto v_reusejp_4178_;
}
else
{
lean_object* v_reuseFailAlloc_4180_; 
v_reuseFailAlloc_4180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4180_, 0, v_a_4174_);
v___x_4179_ = v_reuseFailAlloc_4180_;
goto v_reusejp_4178_;
}
v_reusejp_4178_:
{
return v___x_4179_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7___boxed(lean_object** _args){
lean_object* v___x_4182_ = _args[0];
lean_object* v___x_4183_ = _args[1];
lean_object* v_is_4184_ = _args[2];
lean_object* v_head_4185_ = _args[3];
lean_object* v_ctors_4186_ = _args[4];
lean_object* v_tail_4187_ = _args[5];
lean_object* v_params_4188_ = _args[6];
lean_object* v_numIndices_4189_ = _args[7];
lean_object* v___x_4190_ = _args[8];
lean_object* v___x_4191_ = _args[9];
lean_object* v___x_4192_ = _args[10];
lean_object* v___x_4193_ = _args[11];
lean_object* v___x_4194_ = _args[12];
lean_object* v_val_4195_ = _args[13];
lean_object* v___x_4196_ = _args[14];
lean_object* v_declName_4197_ = _args[15];
lean_object* v_levelParams_4198_ = _args[16];
lean_object* v___x_4199_ = _args[17];
lean_object* v_numParams_4200_ = _args[18];
lean_object* v___x_4201_ = _args[19];
lean_object* v_heq_4202_ = _args[20];
lean_object* v___y_4203_ = _args[21];
lean_object* v___y_4204_ = _args[22];
lean_object* v___y_4205_ = _args[23];
lean_object* v___y_4206_ = _args[24];
lean_object* v___y_4207_ = _args[25];
_start:
{
lean_object* v_res_4208_; 
v_res_4208_ = l_Lean_mkCasesOnSameCtor___lam__7(v___x_4182_, v___x_4183_, v_is_4184_, v_head_4185_, v_ctors_4186_, v_tail_4187_, v_params_4188_, v_numIndices_4189_, v___x_4190_, v___x_4191_, v___x_4192_, v___x_4193_, v___x_4194_, v_val_4195_, v___x_4196_, v_declName_4197_, v_levelParams_4198_, v___x_4199_, v_numParams_4200_, v___x_4201_, v_heq_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_);
lean_dec(v___y_4206_);
lean_dec_ref(v___y_4205_);
lean_dec(v___y_4204_);
lean_dec_ref(v___y_4203_);
return v_res_4208_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8(lean_object* v___x_4209_, lean_object* v_x1_4210_, lean_object* v_indName_4211_, lean_object* v_tail_4212_, lean_object* v_params_4213_, lean_object* v_is_4214_, lean_object* v___x_4215_, lean_object* v_head_4216_, lean_object* v_ctors_4217_, lean_object* v_numIndices_4218_, lean_object* v___x_4219_, lean_object* v___x_4220_, lean_object* v_val_4221_, lean_object* v_declName_4222_, lean_object* v_levelParams_4223_, lean_object* v_numParams_4224_, lean_object* v___x_4225_, lean_object* v_x2_4226_, lean_object* v_x_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_){
_start:
{
lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___f_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; 
v___x_4233_ = lean_unsigned_to_nat(0u);
v___x_4234_ = lean_array_get_borrowed(v___x_4209_, v_x1_4210_, v___x_4233_);
v___x_4235_ = lean_array_get_borrowed(v___x_4209_, v_x2_4226_, v___x_4233_);
v___x_4236_ = l_Lean_mkCtorIdxName(v_indName_4211_);
lean_inc(v_tail_4212_);
v___x_4237_ = l_Lean_mkConst(v___x_4236_, v_tail_4212_);
lean_inc_ref(v_params_4213_);
v___x_4238_ = l_Array_append___redArg(v_params_4213_, v_is_4214_);
v___x_4239_ = lean_mk_empty_array_with_capacity(v___x_4215_);
lean_inc_n(v___x_4234_, 2);
lean_inc_ref_n(v___x_4239_, 2);
v___x_4240_ = lean_array_push(v___x_4239_, v___x_4234_);
lean_inc_ref(v___x_4238_);
v___x_4241_ = l_Array_append___redArg(v___x_4238_, v___x_4240_);
lean_inc_ref(v___x_4237_);
v___x_4242_ = l_Lean_mkAppN(v___x_4237_, v___x_4241_);
lean_dec_ref(v___x_4241_);
lean_inc_n(v___x_4235_, 2);
v___x_4243_ = lean_array_push(v___x_4239_, v___x_4235_);
lean_inc_ref(v___x_4243_);
v___f_4244_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__7___boxed), 26, 20);
lean_closure_set(v___f_4244_, 0, v___x_4234_);
lean_closure_set(v___f_4244_, 1, v___x_4235_);
lean_closure_set(v___f_4244_, 2, v_is_4214_);
lean_closure_set(v___f_4244_, 3, v_head_4216_);
lean_closure_set(v___f_4244_, 4, v_ctors_4217_);
lean_closure_set(v___f_4244_, 5, v_tail_4212_);
lean_closure_set(v___f_4244_, 6, v_params_4213_);
lean_closure_set(v___f_4244_, 7, v_numIndices_4218_);
lean_closure_set(v___f_4244_, 8, v___x_4215_);
lean_closure_set(v___f_4244_, 9, v___x_4219_);
lean_closure_set(v___f_4244_, 10, v___x_4220_);
lean_closure_set(v___f_4244_, 11, v___x_4240_);
lean_closure_set(v___f_4244_, 12, v___x_4243_);
lean_closure_set(v___f_4244_, 13, v_val_4221_);
lean_closure_set(v___f_4244_, 14, v___x_4239_);
lean_closure_set(v___f_4244_, 15, v_declName_4222_);
lean_closure_set(v___f_4244_, 16, v_levelParams_4223_);
lean_closure_set(v___f_4244_, 17, v___x_4233_);
lean_closure_set(v___f_4244_, 18, v_numParams_4224_);
lean_closure_set(v___f_4244_, 19, v___x_4225_);
v___x_4245_ = l_Array_append___redArg(v___x_4238_, v___x_4243_);
lean_dec_ref(v___x_4243_);
v___x_4246_ = l_Lean_mkAppN(v___x_4237_, v___x_4245_);
lean_dec_ref(v___x_4245_);
v___x_4247_ = l_Lean_Meta_mkEq(v___x_4242_, v___x_4246_, v___y_4228_, v___y_4229_, v___y_4230_, v___y_4231_);
if (lean_ptr_tag(v___x_4247_) == 0)
{
lean_object* v_a_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; 
v_a_4248_ = lean_ctor_get(v___x_4247_, 0);
lean_inc(v_a_4248_);
lean_dec_ref_known(v___x_4247_, 1);
v___x_4249_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
v___x_4250_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_4249_, v_a_4248_, v___f_4244_, v___y_4228_, v___y_4229_, v___y_4230_, v___y_4231_);
return v___x_4250_;
}
else
{
lean_object* v_a_4251_; lean_object* v___x_4253_; uint8_t v_isShared_4254_; uint8_t v_isSharedCheck_4258_; 
lean_dec_ref(v___f_4244_);
v_a_4251_ = lean_ctor_get(v___x_4247_, 0);
v_isSharedCheck_4258_ = !lean_is_exclusive(v___x_4247_);
if (v_isSharedCheck_4258_ == 0)
{
v___x_4253_ = v___x_4247_;
v_isShared_4254_ = v_isSharedCheck_4258_;
goto v_resetjp_4252_;
}
else
{
lean_inc(v_a_4251_);
lean_dec(v___x_4247_);
v___x_4253_ = lean_box(0);
v_isShared_4254_ = v_isSharedCheck_4258_;
goto v_resetjp_4252_;
}
v_resetjp_4252_:
{
lean_object* v___x_4256_; 
if (v_isShared_4254_ == 0)
{
v___x_4256_ = v___x_4253_;
goto v_reusejp_4255_;
}
else
{
lean_object* v_reuseFailAlloc_4257_; 
v_reuseFailAlloc_4257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4257_, 0, v_a_4251_);
v___x_4256_ = v_reuseFailAlloc_4257_;
goto v_reusejp_4255_;
}
v_reusejp_4255_:
{
return v___x_4256_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8___boxed(lean_object** _args){
lean_object* v___x_4259_ = _args[0];
lean_object* v_x1_4260_ = _args[1];
lean_object* v_indName_4261_ = _args[2];
lean_object* v_tail_4262_ = _args[3];
lean_object* v_params_4263_ = _args[4];
lean_object* v_is_4264_ = _args[5];
lean_object* v___x_4265_ = _args[6];
lean_object* v_head_4266_ = _args[7];
lean_object* v_ctors_4267_ = _args[8];
lean_object* v_numIndices_4268_ = _args[9];
lean_object* v___x_4269_ = _args[10];
lean_object* v___x_4270_ = _args[11];
lean_object* v_val_4271_ = _args[12];
lean_object* v_declName_4272_ = _args[13];
lean_object* v_levelParams_4273_ = _args[14];
lean_object* v_numParams_4274_ = _args[15];
lean_object* v___x_4275_ = _args[16];
lean_object* v_x2_4276_ = _args[17];
lean_object* v_x_4277_ = _args[18];
lean_object* v___y_4278_ = _args[19];
lean_object* v___y_4279_ = _args[20];
lean_object* v___y_4280_ = _args[21];
lean_object* v___y_4281_ = _args[22];
lean_object* v___y_4282_ = _args[23];
_start:
{
lean_object* v_res_4283_; 
v_res_4283_ = l_Lean_mkCasesOnSameCtor___lam__8(v___x_4259_, v_x1_4260_, v_indName_4261_, v_tail_4262_, v_params_4263_, v_is_4264_, v___x_4265_, v_head_4266_, v_ctors_4267_, v_numIndices_4268_, v___x_4269_, v___x_4270_, v_val_4271_, v_declName_4272_, v_levelParams_4273_, v_numParams_4274_, v___x_4275_, v_x2_4276_, v_x_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_);
lean_dec(v___y_4281_);
lean_dec_ref(v___y_4280_);
lean_dec(v___y_4279_);
lean_dec_ref(v___y_4278_);
lean_dec_ref(v_x_4277_);
lean_dec_ref(v_x2_4276_);
lean_dec_ref(v_x1_4260_);
lean_dec_ref(v___x_4259_);
return v_res_4283_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9(lean_object* v___x_4284_, lean_object* v_indName_4285_, lean_object* v_tail_4286_, lean_object* v_params_4287_, lean_object* v_is_4288_, lean_object* v___x_4289_, lean_object* v_head_4290_, lean_object* v_ctors_4291_, lean_object* v_numIndices_4292_, lean_object* v___x_4293_, lean_object* v___x_4294_, lean_object* v_val_4295_, lean_object* v_declName_4296_, lean_object* v_levelParams_4297_, lean_object* v_numParams_4298_, lean_object* v___x_4299_, lean_object* v_t_4300_, lean_object* v___x_4301_, lean_object* v_x1_4302_, lean_object* v_x_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_){
_start:
{
lean_object* v___f_4309_; uint8_t v___x_4310_; lean_object* v___x_4311_; 
v___f_4309_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__8___boxed), 24, 17);
lean_closure_set(v___f_4309_, 0, v___x_4284_);
lean_closure_set(v___f_4309_, 1, v_x1_4302_);
lean_closure_set(v___f_4309_, 2, v_indName_4285_);
lean_closure_set(v___f_4309_, 3, v_tail_4286_);
lean_closure_set(v___f_4309_, 4, v_params_4287_);
lean_closure_set(v___f_4309_, 5, v_is_4288_);
lean_closure_set(v___f_4309_, 6, v___x_4289_);
lean_closure_set(v___f_4309_, 7, v_head_4290_);
lean_closure_set(v___f_4309_, 8, v_ctors_4291_);
lean_closure_set(v___f_4309_, 9, v_numIndices_4292_);
lean_closure_set(v___f_4309_, 10, v___x_4293_);
lean_closure_set(v___f_4309_, 11, v___x_4294_);
lean_closure_set(v___f_4309_, 12, v_val_4295_);
lean_closure_set(v___f_4309_, 13, v_declName_4296_);
lean_closure_set(v___f_4309_, 14, v_levelParams_4297_);
lean_closure_set(v___f_4309_, 15, v_numParams_4298_);
lean_closure_set(v___f_4309_, 16, v___x_4299_);
v___x_4310_ = 0;
v___x_4311_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_4300_, v___x_4301_, v___f_4309_, v___x_4310_, v___x_4310_, v___y_4304_, v___y_4305_, v___y_4306_, v___y_4307_);
return v___x_4311_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9___boxed(lean_object** _args){
lean_object* v___x_4312_ = _args[0];
lean_object* v_indName_4313_ = _args[1];
lean_object* v_tail_4314_ = _args[2];
lean_object* v_params_4315_ = _args[3];
lean_object* v_is_4316_ = _args[4];
lean_object* v___x_4317_ = _args[5];
lean_object* v_head_4318_ = _args[6];
lean_object* v_ctors_4319_ = _args[7];
lean_object* v_numIndices_4320_ = _args[8];
lean_object* v___x_4321_ = _args[9];
lean_object* v___x_4322_ = _args[10];
lean_object* v_val_4323_ = _args[11];
lean_object* v_declName_4324_ = _args[12];
lean_object* v_levelParams_4325_ = _args[13];
lean_object* v_numParams_4326_ = _args[14];
lean_object* v___x_4327_ = _args[15];
lean_object* v_t_4328_ = _args[16];
lean_object* v___x_4329_ = _args[17];
lean_object* v_x1_4330_ = _args[18];
lean_object* v_x_4331_ = _args[19];
lean_object* v___y_4332_ = _args[20];
lean_object* v___y_4333_ = _args[21];
lean_object* v___y_4334_ = _args[22];
lean_object* v___y_4335_ = _args[23];
lean_object* v___y_4336_ = _args[24];
_start:
{
lean_object* v_res_4337_; 
v_res_4337_ = l_Lean_mkCasesOnSameCtor___lam__9(v___x_4312_, v_indName_4313_, v_tail_4314_, v_params_4315_, v_is_4316_, v___x_4317_, v_head_4318_, v_ctors_4319_, v_numIndices_4320_, v___x_4321_, v___x_4322_, v_val_4323_, v_declName_4324_, v_levelParams_4325_, v_numParams_4326_, v___x_4327_, v_t_4328_, v___x_4329_, v_x1_4330_, v_x_4331_, v___y_4332_, v___y_4333_, v___y_4334_, v___y_4335_);
lean_dec(v___y_4335_);
lean_dec_ref(v___y_4334_);
lean_dec(v___y_4333_);
lean_dec_ref(v___y_4332_);
lean_dec_ref(v_x_4331_);
return v_res_4337_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10(lean_object* v___x_4338_, lean_object* v_indName_4339_, lean_object* v_tail_4340_, lean_object* v_params_4341_, lean_object* v_head_4342_, lean_object* v_ctors_4343_, lean_object* v_numIndices_4344_, lean_object* v___x_4345_, lean_object* v___x_4346_, lean_object* v_val_4347_, lean_object* v_declName_4348_, lean_object* v_levelParams_4349_, lean_object* v_numParams_4350_, lean_object* v___x_4351_, lean_object* v_is_4352_, lean_object* v_t_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_){
_start:
{
lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___f_4361_; uint8_t v___x_4362_; lean_object* v___x_4363_; 
v___x_4359_ = lean_unsigned_to_nat(1u);
v___x_4360_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0));
lean_inc_ref(v_t_4353_);
v___f_4361_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__9___boxed), 25, 18);
lean_closure_set(v___f_4361_, 0, v___x_4338_);
lean_closure_set(v___f_4361_, 1, v_indName_4339_);
lean_closure_set(v___f_4361_, 2, v_tail_4340_);
lean_closure_set(v___f_4361_, 3, v_params_4341_);
lean_closure_set(v___f_4361_, 4, v_is_4352_);
lean_closure_set(v___f_4361_, 5, v___x_4359_);
lean_closure_set(v___f_4361_, 6, v_head_4342_);
lean_closure_set(v___f_4361_, 7, v_ctors_4343_);
lean_closure_set(v___f_4361_, 8, v_numIndices_4344_);
lean_closure_set(v___f_4361_, 9, v___x_4345_);
lean_closure_set(v___f_4361_, 10, v___x_4346_);
lean_closure_set(v___f_4361_, 11, v_val_4347_);
lean_closure_set(v___f_4361_, 12, v_declName_4348_);
lean_closure_set(v___f_4361_, 13, v_levelParams_4349_);
lean_closure_set(v___f_4361_, 14, v_numParams_4350_);
lean_closure_set(v___f_4361_, 15, v___x_4351_);
lean_closure_set(v___f_4361_, 16, v_t_4353_);
lean_closure_set(v___f_4361_, 17, v___x_4360_);
v___x_4362_ = 0;
v___x_4363_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_4353_, v___x_4360_, v___f_4361_, v___x_4362_, v___x_4362_, v___y_4354_, v___y_4355_, v___y_4356_, v___y_4357_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10___boxed(lean_object** _args){
lean_object* v___x_4364_ = _args[0];
lean_object* v_indName_4365_ = _args[1];
lean_object* v_tail_4366_ = _args[2];
lean_object* v_params_4367_ = _args[3];
lean_object* v_head_4368_ = _args[4];
lean_object* v_ctors_4369_ = _args[5];
lean_object* v_numIndices_4370_ = _args[6];
lean_object* v___x_4371_ = _args[7];
lean_object* v___x_4372_ = _args[8];
lean_object* v_val_4373_ = _args[9];
lean_object* v_declName_4374_ = _args[10];
lean_object* v_levelParams_4375_ = _args[11];
lean_object* v_numParams_4376_ = _args[12];
lean_object* v___x_4377_ = _args[13];
lean_object* v_is_4378_ = _args[14];
lean_object* v_t_4379_ = _args[15];
lean_object* v___y_4380_ = _args[16];
lean_object* v___y_4381_ = _args[17];
lean_object* v___y_4382_ = _args[18];
lean_object* v___y_4383_ = _args[19];
lean_object* v___y_4384_ = _args[20];
_start:
{
lean_object* v_res_4385_; 
v_res_4385_ = l_Lean_mkCasesOnSameCtor___lam__10(v___x_4364_, v_indName_4365_, v_tail_4366_, v_params_4367_, v_head_4368_, v_ctors_4369_, v_numIndices_4370_, v___x_4371_, v___x_4372_, v_val_4373_, v_declName_4374_, v_levelParams_4375_, v_numParams_4376_, v___x_4377_, v_is_4378_, v_t_4379_, v___y_4380_, v___y_4381_, v___y_4382_, v___y_4383_);
lean_dec(v___y_4383_);
lean_dec_ref(v___y_4382_);
lean_dec(v___y_4381_);
lean_dec_ref(v___y_4380_);
return v_res_4385_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11(lean_object* v___x_4386_, lean_object* v_indName_4387_, lean_object* v_tail_4388_, lean_object* v_head_4389_, lean_object* v_ctors_4390_, lean_object* v_numIndices_4391_, lean_object* v___x_4392_, lean_object* v___x_4393_, lean_object* v_val_4394_, lean_object* v_declName_4395_, lean_object* v_levelParams_4396_, lean_object* v_numParams_4397_, lean_object* v_params_4398_, lean_object* v_t_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_){
_start:
{
lean_object* v___x_4405_; lean_object* v___f_4406_; lean_object* v___x_4407_; uint8_t v___x_4408_; lean_object* v___x_4409_; 
v___x_4405_ = l_Lean_Expr_bindingBody_x21(v_t_4399_);
lean_inc_ref(v___x_4405_);
lean_inc(v_numIndices_4391_);
v___f_4406_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__10___boxed), 21, 14);
lean_closure_set(v___f_4406_, 0, v___x_4386_);
lean_closure_set(v___f_4406_, 1, v_indName_4387_);
lean_closure_set(v___f_4406_, 2, v_tail_4388_);
lean_closure_set(v___f_4406_, 3, v_params_4398_);
lean_closure_set(v___f_4406_, 4, v_head_4389_);
lean_closure_set(v___f_4406_, 5, v_ctors_4390_);
lean_closure_set(v___f_4406_, 6, v_numIndices_4391_);
lean_closure_set(v___f_4406_, 7, v___x_4392_);
lean_closure_set(v___f_4406_, 8, v___x_4393_);
lean_closure_set(v___f_4406_, 9, v_val_4394_);
lean_closure_set(v___f_4406_, 10, v_declName_4395_);
lean_closure_set(v___f_4406_, 11, v_levelParams_4396_);
lean_closure_set(v___f_4406_, 12, v_numParams_4397_);
lean_closure_set(v___f_4406_, 13, v___x_4405_);
v___x_4407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4407_, 0, v_numIndices_4391_);
v___x_4408_ = 0;
v___x_4409_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_4405_, v___x_4407_, v___f_4406_, v___x_4408_, v___x_4408_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_);
return v___x_4409_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11___boxed(lean_object** _args){
lean_object* v___x_4410_ = _args[0];
lean_object* v_indName_4411_ = _args[1];
lean_object* v_tail_4412_ = _args[2];
lean_object* v_head_4413_ = _args[3];
lean_object* v_ctors_4414_ = _args[4];
lean_object* v_numIndices_4415_ = _args[5];
lean_object* v___x_4416_ = _args[6];
lean_object* v___x_4417_ = _args[7];
lean_object* v_val_4418_ = _args[8];
lean_object* v_declName_4419_ = _args[9];
lean_object* v_levelParams_4420_ = _args[10];
lean_object* v_numParams_4421_ = _args[11];
lean_object* v_params_4422_ = _args[12];
lean_object* v_t_4423_ = _args[13];
lean_object* v___y_4424_ = _args[14];
lean_object* v___y_4425_ = _args[15];
lean_object* v___y_4426_ = _args[16];
lean_object* v___y_4427_ = _args[17];
lean_object* v___y_4428_ = _args[18];
_start:
{
lean_object* v_res_4429_; 
v_res_4429_ = l_Lean_mkCasesOnSameCtor___lam__11(v___x_4410_, v_indName_4411_, v_tail_4412_, v_head_4413_, v_ctors_4414_, v_numIndices_4415_, v___x_4416_, v___x_4417_, v_val_4418_, v_declName_4419_, v_levelParams_4420_, v_numParams_4421_, v_params_4422_, v_t_4423_, v___y_4424_, v___y_4425_, v___y_4426_, v___y_4427_);
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec(v___y_4425_);
lean_dec_ref(v___y_4424_);
lean_dec_ref(v_t_4423_);
return v_res_4429_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___closed__3(void){
_start:
{
lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; 
v___x_4434_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__2));
v___x_4435_ = lean_unsigned_to_nat(58u);
v___x_4436_ = lean_unsigned_to_nat(142u);
v___x_4437_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__2));
v___x_4438_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_4439_ = l_mkPanicMessageWithDecl(v___x_4438_, v___x_4437_, v___x_4436_, v___x_4435_, v___x_4434_);
return v___x_4439_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___closed__4(void){
_start:
{
lean_object* v___x_4440_; lean_object* v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; 
v___x_4440_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__4));
v___x_4441_ = lean_unsigned_to_nat(60u);
v___x_4442_ = lean_unsigned_to_nat(136u);
v___x_4443_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__2));
v___x_4444_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_4445_ = l_mkPanicMessageWithDecl(v___x_4444_, v___x_4443_, v___x_4442_, v___x_4441_, v___x_4440_);
return v___x_4445_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor(lean_object* v_declName_4446_, lean_object* v_indName_4447_, lean_object* v_a_4448_, lean_object* v_a_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_){
_start:
{
lean_object* v___x_4453_; lean_object* v___x_4454_; 
v___x_4453_ = l_Lean_instInhabitedExpr;
lean_inc(v_indName_4447_);
v___x_4454_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_indName_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_);
if (lean_ptr_tag(v___x_4454_) == 0)
{
lean_object* v_a_4455_; 
v_a_4455_ = lean_ctor_get(v___x_4454_, 0);
lean_inc(v_a_4455_);
lean_dec_ref_known(v___x_4454_, 1);
if (lean_obj_tag(v_a_4455_) == 5)
{
lean_object* v_val_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; 
v_val_4456_ = lean_ctor_get(v_a_4455_, 0);
lean_inc_ref(v_val_4456_);
lean_dec_ref_known(v_a_4455_, 1);
v___x_4457_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__1));
lean_inc(v_declName_4446_);
v___x_4458_ = l_Lean_Name_append(v_declName_4446_, v___x_4457_);
lean_inc(v_indName_4447_);
lean_inc(v___x_4458_);
v___x_4459_ = l_Lean_mkCasesOnSameCtorHet(v___x_4458_, v_indName_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_);
if (lean_ptr_tag(v___x_4459_) == 0)
{
lean_object* v___x_4461_; uint8_t v_isShared_4462_; uint8_t v_isSharedCheck_4491_; 
v_isSharedCheck_4491_ = !lean_is_exclusive(v___x_4459_);
if (v_isSharedCheck_4491_ == 0)
{
lean_object* v_unused_4492_; 
v_unused_4492_ = lean_ctor_get(v___x_4459_, 0);
lean_dec(v_unused_4492_);
v___x_4461_ = v___x_4459_;
v_isShared_4462_ = v_isSharedCheck_4491_;
goto v_resetjp_4460_;
}
else
{
lean_dec(v___x_4459_);
v___x_4461_ = lean_box(0);
v_isShared_4462_ = v_isSharedCheck_4491_;
goto v_resetjp_4460_;
}
v_resetjp_4460_:
{
lean_object* v___x_4463_; lean_object* v___x_4464_; 
lean_inc(v_indName_4447_);
v___x_4463_ = l_Lean_mkCasesOnName(v_indName_4447_);
v___x_4464_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v___x_4463_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_);
if (lean_ptr_tag(v___x_4464_) == 0)
{
lean_object* v_a_4465_; lean_object* v_levelParams_4466_; lean_object* v_type_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; 
v_a_4465_ = lean_ctor_get(v___x_4464_, 0);
lean_inc(v_a_4465_);
lean_dec_ref_known(v___x_4464_, 1);
v_levelParams_4466_ = lean_ctor_get(v_a_4465_, 1);
lean_inc_n(v_levelParams_4466_, 2);
v_type_4467_ = lean_ctor_get(v_a_4465_, 2);
lean_inc_ref(v_type_4467_);
lean_dec(v_a_4465_);
v___x_4468_ = lean_box(0);
v___x_4469_ = l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(v_levelParams_4466_, v___x_4468_);
if (lean_obj_tag(v___x_4469_) == 1)
{
lean_object* v_head_4470_; lean_object* v_tail_4471_; lean_object* v_numParams_4472_; lean_object* v_numIndices_4473_; lean_object* v_ctors_4474_; lean_object* v___f_4475_; lean_object* v___x_4477_; 
v_head_4470_ = lean_ctor_get(v___x_4469_, 0);
lean_inc(v_head_4470_);
v_tail_4471_ = lean_ctor_get(v___x_4469_, 1);
lean_inc(v_tail_4471_);
v_numParams_4472_ = lean_ctor_get(v_val_4456_, 1);
lean_inc_n(v_numParams_4472_, 2);
v_numIndices_4473_ = lean_ctor_get(v_val_4456_, 2);
lean_inc(v_numIndices_4473_);
v_ctors_4474_ = lean_ctor_get(v_val_4456_, 4);
lean_inc(v_ctors_4474_);
v___f_4475_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__11___boxed), 19, 12);
lean_closure_set(v___f_4475_, 0, v___x_4453_);
lean_closure_set(v___f_4475_, 1, v_indName_4447_);
lean_closure_set(v___f_4475_, 2, v_tail_4471_);
lean_closure_set(v___f_4475_, 3, v_head_4470_);
lean_closure_set(v___f_4475_, 4, v_ctors_4474_);
lean_closure_set(v___f_4475_, 5, v_numIndices_4473_);
lean_closure_set(v___f_4475_, 6, v___x_4458_);
lean_closure_set(v___f_4475_, 7, v___x_4469_);
lean_closure_set(v___f_4475_, 8, v_val_4456_);
lean_closure_set(v___f_4475_, 9, v_declName_4446_);
lean_closure_set(v___f_4475_, 10, v_levelParams_4466_);
lean_closure_set(v___f_4475_, 11, v_numParams_4472_);
if (v_isShared_4462_ == 0)
{
lean_ctor_set_tag(v___x_4461_, 1);
lean_ctor_set(v___x_4461_, 0, v_numParams_4472_);
v___x_4477_ = v___x_4461_;
goto v_reusejp_4476_;
}
else
{
lean_object* v_reuseFailAlloc_4480_; 
v_reuseFailAlloc_4480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4480_, 0, v_numParams_4472_);
v___x_4477_ = v_reuseFailAlloc_4480_;
goto v_reusejp_4476_;
}
v_reusejp_4476_:
{
uint8_t v___x_4478_; lean_object* v___x_4479_; 
v___x_4478_ = 0;
v___x_4479_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_4467_, v___x_4477_, v___f_4475_, v___x_4478_, v___x_4478_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_);
return v___x_4479_;
}
}
else
{
lean_object* v___x_4481_; lean_object* v___x_4482_; 
lean_dec(v___x_4469_);
lean_dec_ref(v_type_4467_);
lean_dec(v_levelParams_4466_);
lean_del_object(v___x_4461_);
lean_dec(v___x_4458_);
lean_dec_ref(v_val_4456_);
lean_dec(v_indName_4447_);
lean_dec(v_declName_4446_);
v___x_4481_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___closed__3, &l_Lean_mkCasesOnSameCtor___closed__3_once, _init_l_Lean_mkCasesOnSameCtor___closed__3);
v___x_4482_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_4481_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_);
return v___x_4482_;
}
}
else
{
lean_object* v_a_4483_; lean_object* v___x_4485_; uint8_t v_isShared_4486_; uint8_t v_isSharedCheck_4490_; 
lean_del_object(v___x_4461_);
lean_dec(v___x_4458_);
lean_dec_ref(v_val_4456_);
lean_dec(v_indName_4447_);
lean_dec(v_declName_4446_);
v_a_4483_ = lean_ctor_get(v___x_4464_, 0);
v_isSharedCheck_4490_ = !lean_is_exclusive(v___x_4464_);
if (v_isSharedCheck_4490_ == 0)
{
v___x_4485_ = v___x_4464_;
v_isShared_4486_ = v_isSharedCheck_4490_;
goto v_resetjp_4484_;
}
else
{
lean_inc(v_a_4483_);
lean_dec(v___x_4464_);
v___x_4485_ = lean_box(0);
v_isShared_4486_ = v_isSharedCheck_4490_;
goto v_resetjp_4484_;
}
v_resetjp_4484_:
{
lean_object* v___x_4488_; 
if (v_isShared_4486_ == 0)
{
v___x_4488_ = v___x_4485_;
goto v_reusejp_4487_;
}
else
{
lean_object* v_reuseFailAlloc_4489_; 
v_reuseFailAlloc_4489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4489_, 0, v_a_4483_);
v___x_4488_ = v_reuseFailAlloc_4489_;
goto v_reusejp_4487_;
}
v_reusejp_4487_:
{
return v___x_4488_;
}
}
}
}
}
else
{
lean_dec(v___x_4458_);
lean_dec_ref(v_val_4456_);
lean_dec(v_indName_4447_);
lean_dec(v_declName_4446_);
return v___x_4459_;
}
}
else
{
lean_object* v___x_4493_; lean_object* v___x_4494_; 
lean_dec(v_a_4455_);
lean_dec(v_indName_4447_);
lean_dec(v_declName_4446_);
v___x_4493_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___closed__4, &l_Lean_mkCasesOnSameCtor___closed__4_once, _init_l_Lean_mkCasesOnSameCtor___closed__4);
v___x_4494_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_4493_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_);
return v___x_4494_;
}
}
else
{
lean_object* v_a_4495_; lean_object* v___x_4497_; uint8_t v_isShared_4498_; uint8_t v_isSharedCheck_4502_; 
lean_dec(v_indName_4447_);
lean_dec(v_declName_4446_);
v_a_4495_ = lean_ctor_get(v___x_4454_, 0);
v_isSharedCheck_4502_ = !lean_is_exclusive(v___x_4454_);
if (v_isSharedCheck_4502_ == 0)
{
v___x_4497_ = v___x_4454_;
v_isShared_4498_ = v_isSharedCheck_4502_;
goto v_resetjp_4496_;
}
else
{
lean_inc(v_a_4495_);
lean_dec(v___x_4454_);
v___x_4497_ = lean_box(0);
v_isShared_4498_ = v_isSharedCheck_4502_;
goto v_resetjp_4496_;
}
v_resetjp_4496_:
{
lean_object* v___x_4500_; 
if (v_isShared_4498_ == 0)
{
v___x_4500_ = v___x_4497_;
goto v_reusejp_4499_;
}
else
{
lean_object* v_reuseFailAlloc_4501_; 
v_reuseFailAlloc_4501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4501_, 0, v_a_4495_);
v___x_4500_ = v_reuseFailAlloc_4501_;
goto v_reusejp_4499_;
}
v_reusejp_4499_:
{
return v___x_4500_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___boxed(lean_object* v_declName_4503_, lean_object* v_indName_4504_, lean_object* v_a_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_){
_start:
{
lean_object* v_res_4510_; 
v_res_4510_ = l_Lean_mkCasesOnSameCtor(v_declName_4503_, v_indName_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_);
lean_dec(v_a_4508_);
lean_dec_ref(v_a_4507_);
lean_dec(v_a_4506_);
lean_dec_ref(v_a_4505_);
return v_res_4510_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(lean_object* v_tail_4511_, lean_object* v_params_4512_, lean_object* v_motive_4513_, lean_object* v_as_4514_, size_t v_sz_4515_, size_t v_i_4516_, lean_object* v_bs_4517_, lean_object* v___y_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_){
_start:
{
lean_object* v___x_4523_; 
v___x_4523_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4511_, v_params_4512_, v_motive_4513_, v_sz_4515_, v_i_4516_, v_bs_4517_, v___y_4518_, v___y_4519_, v___y_4520_, v___y_4521_);
return v___x_4523_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___boxed(lean_object* v_tail_4524_, lean_object* v_params_4525_, lean_object* v_motive_4526_, lean_object* v_as_4527_, lean_object* v_sz_4528_, lean_object* v_i_4529_, lean_object* v_bs_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_){
_start:
{
size_t v_sz_boxed_4536_; size_t v_i_boxed_4537_; lean_object* v_res_4538_; 
v_sz_boxed_4536_ = lean_unbox_usize(v_sz_4528_);
lean_dec(v_sz_4528_);
v_i_boxed_4537_ = lean_unbox_usize(v_i_4529_);
lean_dec(v_i_4529_);
v_res_4538_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(v_tail_4524_, v_params_4525_, v_motive_4526_, v_as_4527_, v_sz_boxed_4536_, v_i_boxed_4537_, v_bs_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_);
lean_dec(v___y_4534_);
lean_dec_ref(v___y_4533_);
lean_dec(v___y_4532_);
lean_dec_ref(v___y_4531_);
lean_dec_ref(v_as_4527_);
lean_dec_ref(v_params_4525_);
return v_res_4538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(lean_object* v_tail_4539_, lean_object* v_params_4540_, lean_object* v_a_4541_, lean_object* v_snd_4542_, lean_object* v_alts_4543_, lean_object* v_as_4544_, size_t v_sz_4545_, size_t v_i_4546_, lean_object* v_bs_4547_, lean_object* v___y_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_){
_start:
{
lean_object* v___x_4553_; 
v___x_4553_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_4539_, v_params_4540_, v_a_4541_, v_snd_4542_, v_alts_4543_, v_sz_4545_, v_i_4546_, v_bs_4547_, v___y_4548_, v___y_4549_, v___y_4550_, v___y_4551_);
return v___x_4553_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___boxed(lean_object* v_tail_4554_, lean_object* v_params_4555_, lean_object* v_a_4556_, lean_object* v_snd_4557_, lean_object* v_alts_4558_, lean_object* v_as_4559_, lean_object* v_sz_4560_, lean_object* v_i_4561_, lean_object* v_bs_4562_, lean_object* v___y_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_){
_start:
{
size_t v_sz_boxed_4568_; size_t v_i_boxed_4569_; lean_object* v_res_4570_; 
v_sz_boxed_4568_ = lean_unbox_usize(v_sz_4560_);
lean_dec(v_sz_4560_);
v_i_boxed_4569_ = lean_unbox_usize(v_i_4561_);
lean_dec(v_i_4561_);
v_res_4570_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(v_tail_4554_, v_params_4555_, v_a_4556_, v_snd_4557_, v_alts_4558_, v_as_4559_, v_sz_boxed_4568_, v_i_boxed_4569_, v_bs_4562_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_);
lean_dec(v___y_4566_);
lean_dec_ref(v___y_4565_);
lean_dec(v___y_4564_);
lean_dec_ref(v___y_4563_);
lean_dec_ref(v_as_4559_);
lean_dec_ref(v_params_4555_);
return v_res_4570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(lean_object* v_matcherName_4571_, lean_object* v_info_4572_, lean_object* v___y_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_){
_start:
{
lean_object* v___x_4578_; 
v___x_4578_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_matcherName_4571_, v_info_4572_, v___y_4574_, v___y_4576_);
return v___x_4578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___boxed(lean_object* v_matcherName_4579_, lean_object* v_info_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_){
_start:
{
lean_object* v_res_4586_; 
v_res_4586_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(v_matcherName_4579_, v_info_4580_, v___y_4581_, v___y_4582_, v___y_4583_, v___y_4584_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
lean_dec(v___y_4582_);
lean_dec_ref(v___y_4581_);
return v_res_4586_;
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
