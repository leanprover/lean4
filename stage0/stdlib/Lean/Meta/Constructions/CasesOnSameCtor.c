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
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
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
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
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
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5;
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
static const lean_array_object l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___closed__0 = (const lean_object*)&l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___closed__0_value;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_30_) == 0)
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
if (lean_obj_tag(v___x_105_) == 0)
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
if (lean_obj_tag(v___x_172_) == 0)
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
lean_object* v___f_296_; lean_object* v___x_17141__overap_297_; lean_object* v___x_298_; 
v___f_296_ = ((lean_object*)(l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16___closed__0));
v___x_17141__overap_297_ = lean_panic_fn_borrowed(v___f_296_, v_msg_290_);
lean_inc(v___y_294_);
lean_inc_ref(v___y_293_);
lean_inc(v___y_292_);
lean_inc_ref(v___y_291_);
v___x_298_ = lean_apply_5(v___x_17141__overap_297_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, lean_box(0));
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
if (lean_obj_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v___x_352_; 
v_a_351_ = lean_ctor_get(v___x_350_, 0);
lean_inc(v_a_351_);
lean_dec_ref_known(v___x_350_, 1);
v___x_352_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_332_, v___f_333_, v___x_329_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
if (lean_obj_tag(v___x_352_) == 0)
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
uint8_t v___x_22231__boxed_402_; uint8_t v___x_22232__boxed_403_; uint8_t v___x_22233__boxed_404_; lean_object* v_res_405_; 
v___x_22231__boxed_402_ = lean_unbox(v___x_383_);
v___x_22232__boxed_403_ = lean_unbox(v___x_384_);
v___x_22233__boxed_404_ = lean_unbox(v___x_385_);
v_res_405_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1(v___x_380_, v_ism2_381_, v_motive_382_, v___x_22231__boxed_402_, v___x_22232__boxed_403_, v___x_22233__boxed_404_, v_a_386_, v___f_387_, v_zs1_388_, v_val_389_, v___x_390_, v_indName_391_, v_v_392_, v___x_393_, v_params_394_, v___x_395_, v_h_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_);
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
uint8_t v___x_22343__boxed_438_; uint8_t v___x_22344__boxed_439_; uint8_t v___x_22345__boxed_440_; lean_object* v_res_441_; 
v___x_22343__boxed_438_ = lean_unbox(v___x_428_);
v___x_22344__boxed_439_ = lean_unbox(v___x_429_);
v___x_22345__boxed_440_ = lean_unbox(v___x_430_);
v_res_441_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__0(v___x_424_, v_alts_425_, v___x_426_, v_zs1_427_, v___x_22343__boxed_438_, v___x_22344__boxed_439_, v___x_22345__boxed_440_, v_zs2_431_, v_x_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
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
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0(void){
_start:
{
lean_object* v___x_442_; lean_object* v_dummy_443_; 
v___x_442_ = lean_box(0);
v_dummy_443_ = l_Lean_Expr_sort___override(v___x_442_);
return v_dummy_443_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5(void){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_450_ = lean_box(0);
v___x_451_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__4));
v___x_452_ = l_Lean_mkConst(v___x_451_, v___x_450_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2(lean_object* v___x_453_, lean_object* v_alts_454_, lean_object* v___x_455_, uint8_t v___x_456_, uint8_t v___x_457_, uint8_t v___x_458_, lean_object* v___x_459_, lean_object* v___x_460_, lean_object* v___x_461_, lean_object* v_ism2_462_, lean_object* v_motive_463_, lean_object* v_a_464_, lean_object* v_val_465_, lean_object* v_indName_466_, lean_object* v_v_467_, lean_object* v___x_468_, lean_object* v_params_469_, lean_object* v___x_470_, lean_object* v___x_471_, lean_object* v___x_472_, lean_object* v_zs1_473_, lean_object* v_ctorRet1_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_){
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
if (lean_obj_tag(v___x_485_) == 0)
{
lean_object* v_a_486_; lean_object* v_dummy_487_; lean_object* v_nargs_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___f_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v_a_486_ = lean_ctor_get(v___x_485_, 0);
lean_inc(v_a_486_);
lean_dec_ref_known(v___x_485_, 1);
v_dummy_487_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0);
v_nargs_488_ = l_Lean_Expr_getAppNumArgs(v_a_486_);
lean_inc(v_nargs_488_);
v___x_489_ = lean_mk_array(v_nargs_488_, v_dummy_487_);
v___x_490_ = lean_nat_sub(v_nargs_488_, v___x_460_);
lean_dec(v_nargs_488_);
v___x_491_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_486_, v___x_489_, v___x_490_);
v___x_492_ = lean_array_get_size(v___x_491_);
v___x_493_ = l_Array_toSubarray___redArg(v___x_491_, v___x_461_, v___x_492_);
v___x_494_ = l_Subarray_copy___redArg(v___x_493_);
v___x_495_ = lean_array_push(v___x_494_, v___x_484_);
v___x_496_ = lean_box(v___x_456_);
v___x_497_ = lean_box(v___x_457_);
v___x_498_ = lean_box(v___x_458_);
lean_inc(v___x_460_);
v___f_499_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__1___boxed), 22, 16);
lean_closure_set(v___f_499_, 0, v___x_495_);
lean_closure_set(v___f_499_, 1, v_ism2_462_);
lean_closure_set(v___f_499_, 2, v_motive_463_);
lean_closure_set(v___f_499_, 3, v___x_496_);
lean_closure_set(v___f_499_, 4, v___x_497_);
lean_closure_set(v___f_499_, 5, v___x_498_);
lean_closure_set(v___f_499_, 6, v_a_464_);
lean_closure_set(v___f_499_, 7, v___f_483_);
lean_closure_set(v___f_499_, 8, v_zs1_473_);
lean_closure_set(v___f_499_, 9, v_val_465_);
lean_closure_set(v___f_499_, 10, v___x_460_);
lean_closure_set(v___f_499_, 11, v_indName_466_);
lean_closure_set(v___f_499_, 12, v_v_467_);
lean_closure_set(v___f_499_, 13, v___x_468_);
lean_closure_set(v___f_499_, 14, v_params_469_);
lean_closure_set(v___f_499_, 15, v___x_470_);
v___x_500_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__2));
v___x_501_ = l_Lean_Level_ofNat(v___x_460_);
lean_dec(v___x_460_);
v___x_502_ = lean_box(0);
v___x_503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_501_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v___x_504_ = l_Lean_mkConst(v___x_500_, v___x_503_);
v___x_505_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__5);
v___x_506_ = l_Lean_mkRawNatLit(v___x_455_);
v___x_507_ = l_Lean_mkApp3(v___x_504_, v___x_505_, v___x_471_, v___x_506_);
v___x_508_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_472_, v___x_507_, v___f_499_, v___y_475_, v___y_476_, v___y_477_, v___y_478_);
return v___x_508_;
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
lean_dec_ref(v_val_465_);
lean_dec_ref(v_a_464_);
lean_dec_ref(v_motive_463_);
lean_dec_ref(v_ism2_462_);
lean_dec(v___x_461_);
lean_dec(v___x_460_);
lean_dec(v___x_455_);
return v___x_485_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_509_ = _args[0];
lean_object* v_alts_510_ = _args[1];
lean_object* v___x_511_ = _args[2];
lean_object* v___x_512_ = _args[3];
lean_object* v___x_513_ = _args[4];
lean_object* v___x_514_ = _args[5];
lean_object* v___x_515_ = _args[6];
lean_object* v___x_516_ = _args[7];
lean_object* v___x_517_ = _args[8];
lean_object* v_ism2_518_ = _args[9];
lean_object* v_motive_519_ = _args[10];
lean_object* v_a_520_ = _args[11];
lean_object* v_val_521_ = _args[12];
lean_object* v_indName_522_ = _args[13];
lean_object* v_v_523_ = _args[14];
lean_object* v___x_524_ = _args[15];
lean_object* v_params_525_ = _args[16];
lean_object* v___x_526_ = _args[17];
lean_object* v___x_527_ = _args[18];
lean_object* v___x_528_ = _args[19];
lean_object* v_zs1_529_ = _args[20];
lean_object* v_ctorRet1_530_ = _args[21];
lean_object* v___y_531_ = _args[22];
lean_object* v___y_532_ = _args[23];
lean_object* v___y_533_ = _args[24];
lean_object* v___y_534_ = _args[25];
lean_object* v___y_535_ = _args[26];
_start:
{
uint8_t v___x_22404__boxed_536_; uint8_t v___x_22405__boxed_537_; uint8_t v___x_22406__boxed_538_; lean_object* v_res_539_; 
v___x_22404__boxed_536_ = lean_unbox(v___x_512_);
v___x_22405__boxed_537_ = lean_unbox(v___x_513_);
v___x_22406__boxed_538_ = lean_unbox(v___x_514_);
v_res_539_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2(v___x_509_, v_alts_510_, v___x_511_, v___x_22404__boxed_536_, v___x_22405__boxed_537_, v___x_22406__boxed_538_, v___x_515_, v___x_516_, v___x_517_, v_ism2_518_, v_motive_519_, v_a_520_, v_val_521_, v_indName_522_, v_v_523_, v___x_524_, v_params_525_, v___x_526_, v___x_527_, v___x_528_, v_zs1_529_, v_ctorRet1_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(lean_object* v_tail_543_, lean_object* v_params_544_, lean_object* v_alts_545_, lean_object* v___x_546_, lean_object* v_ism2_547_, lean_object* v_motive_548_, lean_object* v_val_549_, lean_object* v_indName_550_, lean_object* v___x_551_, lean_object* v___x_552_, lean_object* v___x_553_, size_t v_sz_554_, size_t v_i_555_, lean_object* v_bs_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
uint8_t v___x_562_; 
v___x_562_ = lean_usize_dec_lt(v_i_555_, v_sz_554_);
if (v___x_562_ == 0)
{
lean_object* v___x_563_; 
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v___x_551_);
lean_dec(v_indName_550_);
lean_dec_ref(v_val_549_);
lean_dec_ref(v_motive_548_);
lean_dec_ref(v_ism2_547_);
lean_dec(v___x_546_);
lean_dec_ref(v_alts_545_);
lean_dec_ref(v_params_544_);
lean_dec(v_tail_543_);
v___x_563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_563_, 0, v_bs_556_);
return v___x_563_;
}
else
{
lean_object* v___x_564_; uint8_t v___x_565_; uint8_t v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v_v_569_; lean_object* v___x_570_; lean_object* v_bs_x27_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_564_ = l_Lean_instInhabitedExpr;
v___x_565_ = 0;
v___x_566_ = 1;
v___x_567_ = lean_unsigned_to_nat(1u);
v___x_568_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
v_v_569_ = lean_array_uget(v_bs_556_, v_i_555_);
v___x_570_ = lean_unsigned_to_nat(0u);
v_bs_x27_571_ = lean_array_uset(v_bs_556_, v_i_555_, v___x_570_);
v___x_572_ = lean_usize_to_nat(v_i_555_);
lean_inc(v_tail_543_);
lean_inc(v_v_569_);
v___x_573_ = l_Lean_mkConst(v_v_569_, v_tail_543_);
v___x_574_ = l_Lean_mkAppN(v___x_573_, v_params_544_);
lean_inc_ref(v___x_574_);
v___x_575_ = lean_infer_type(v___x_574_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
if (lean_obj_tag(v___x_575_) == 0)
{
lean_object* v_a_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___f_580_; lean_object* v___x_581_; 
v_a_576_ = lean_ctor_get(v___x_575_, 0);
lean_inc_n(v_a_576_, 2);
lean_dec_ref_known(v___x_575_, 1);
v___x_577_ = lean_box(v___x_565_);
v___x_578_ = lean_box(v___x_562_);
v___x_579_ = lean_box(v___x_566_);
lean_inc_ref(v___x_553_);
lean_inc(v___x_552_);
lean_inc_ref(v_params_544_);
lean_inc(v___x_551_);
lean_inc(v_indName_550_);
lean_inc_ref(v_val_549_);
lean_inc_ref(v_motive_548_);
lean_inc_ref(v_ism2_547_);
lean_inc(v___x_546_);
lean_inc_ref(v_alts_545_);
v___f_580_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___boxed), 27, 20);
lean_closure_set(v___f_580_, 0, v___x_564_);
lean_closure_set(v___f_580_, 1, v_alts_545_);
lean_closure_set(v___f_580_, 2, v___x_572_);
lean_closure_set(v___f_580_, 3, v___x_577_);
lean_closure_set(v___f_580_, 4, v___x_578_);
lean_closure_set(v___f_580_, 5, v___x_579_);
lean_closure_set(v___f_580_, 6, v___x_574_);
lean_closure_set(v___f_580_, 7, v___x_567_);
lean_closure_set(v___f_580_, 8, v___x_546_);
lean_closure_set(v___f_580_, 9, v_ism2_547_);
lean_closure_set(v___f_580_, 10, v_motive_548_);
lean_closure_set(v___f_580_, 11, v_a_576_);
lean_closure_set(v___f_580_, 12, v_val_549_);
lean_closure_set(v___f_580_, 13, v_indName_550_);
lean_closure_set(v___f_580_, 14, v_v_569_);
lean_closure_set(v___f_580_, 15, v___x_551_);
lean_closure_set(v___f_580_, 16, v_params_544_);
lean_closure_set(v___f_580_, 17, v___x_552_);
lean_closure_set(v___f_580_, 18, v___x_553_);
lean_closure_set(v___f_580_, 19, v___x_568_);
v___x_581_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_576_, v___f_580_, v___x_565_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
if (lean_obj_tag(v___x_581_) == 0)
{
lean_object* v_a_582_; size_t v___x_583_; size_t v___x_584_; lean_object* v___x_585_; 
v_a_582_ = lean_ctor_get(v___x_581_, 0);
lean_inc(v_a_582_);
lean_dec_ref_known(v___x_581_, 1);
v___x_583_ = ((size_t)1ULL);
v___x_584_ = lean_usize_add(v_i_555_, v___x_583_);
v___x_585_ = lean_array_uset(v_bs_x27_571_, v_i_555_, v_a_582_);
v_i_555_ = v___x_584_;
v_bs_556_ = v___x_585_;
goto _start;
}
else
{
lean_object* v_a_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_594_; 
lean_dec_ref(v_bs_x27_571_);
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v___x_551_);
lean_dec(v_indName_550_);
lean_dec_ref(v_val_549_);
lean_dec_ref(v_motive_548_);
lean_dec_ref(v_ism2_547_);
lean_dec(v___x_546_);
lean_dec_ref(v_alts_545_);
lean_dec_ref(v_params_544_);
lean_dec(v_tail_543_);
v_a_587_ = lean_ctor_get(v___x_581_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_581_);
if (v_isSharedCheck_594_ == 0)
{
v___x_589_ = v___x_581_;
v_isShared_590_ = v_isSharedCheck_594_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_a_587_);
lean_dec(v___x_581_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_594_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_592_; 
if (v_isShared_590_ == 0)
{
v___x_592_ = v___x_589_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_a_587_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
}
else
{
lean_object* v_a_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_602_; 
lean_dec_ref(v___x_574_);
lean_dec(v___x_572_);
lean_dec_ref(v_bs_x27_571_);
lean_dec(v_v_569_);
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v___x_551_);
lean_dec(v_indName_550_);
lean_dec_ref(v_val_549_);
lean_dec_ref(v_motive_548_);
lean_dec_ref(v_ism2_547_);
lean_dec(v___x_546_);
lean_dec_ref(v_alts_545_);
lean_dec_ref(v_params_544_);
lean_dec(v_tail_543_);
v_a_595_ = lean_ctor_get(v___x_575_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_602_ == 0)
{
v___x_597_ = v___x_575_;
v_isShared_598_ = v_isSharedCheck_602_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_a_595_);
lean_dec(v___x_575_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_602_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_600_; 
if (v_isShared_598_ == 0)
{
v___x_600_ = v___x_597_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_a_595_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
return v___x_600_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___boxed(lean_object** _args){
lean_object* v_tail_603_ = _args[0];
lean_object* v_params_604_ = _args[1];
lean_object* v_alts_605_ = _args[2];
lean_object* v___x_606_ = _args[3];
lean_object* v_ism2_607_ = _args[4];
lean_object* v_motive_608_ = _args[5];
lean_object* v_val_609_ = _args[6];
lean_object* v_indName_610_ = _args[7];
lean_object* v___x_611_ = _args[8];
lean_object* v___x_612_ = _args[9];
lean_object* v___x_613_ = _args[10];
lean_object* v_sz_614_ = _args[11];
lean_object* v_i_615_ = _args[12];
lean_object* v_bs_616_ = _args[13];
lean_object* v___y_617_ = _args[14];
lean_object* v___y_618_ = _args[15];
lean_object* v___y_619_ = _args[16];
lean_object* v___y_620_ = _args[17];
lean_object* v___y_621_ = _args[18];
_start:
{
size_t v_sz_boxed_622_; size_t v_i_boxed_623_; lean_object* v_res_624_; 
v_sz_boxed_622_ = lean_unbox_usize(v_sz_614_);
lean_dec(v_sz_614_);
v_i_boxed_623_ = lean_unbox_usize(v_i_615_);
lean_dec(v_i_615_);
v_res_624_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_603_, v_params_604_, v_alts_605_, v___x_606_, v_ism2_607_, v_motive_608_, v_val_609_, v_indName_610_, v___x_611_, v___x_612_, v___x_613_, v_sz_boxed_622_, v_i_boxed_623_, v_bs_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_);
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
lean_dec(v___y_618_);
lean_dec_ref(v___y_617_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0(lean_object* v_motive_625_, lean_object* v___x_626_, lean_object* v_a_627_, lean_object* v_ism1_628_, uint8_t v___x_629_, uint8_t v___x_630_, uint8_t v___x_631_, lean_object* v_name_632_, lean_object* v___x_633_, lean_object* v_params_634_, lean_object* v___x_635_, lean_object* v_tail_636_, lean_object* v_alts_637_, lean_object* v_numParams_638_, lean_object* v_ism2_639_, lean_object* v_val_640_, lean_object* v_indName_641_, lean_object* v___x_642_, lean_object* v___x_643_, lean_object* v___x_644_, lean_object* v_heq_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_){
_start:
{
lean_object* v___x_651_; lean_object* v___x_652_; 
lean_inc_ref(v_motive_625_);
v___x_651_ = l_Lean_mkAppN(v_motive_625_, v___x_626_);
v___x_652_ = l_Lean_mkArrow(v_a_627_, v___x_651_, v___y_648_, v___y_649_);
if (lean_obj_tag(v___x_652_) == 0)
{
lean_object* v_a_653_; lean_object* v___x_654_; 
v_a_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc(v_a_653_);
lean_dec_ref_known(v___x_652_, 1);
v___x_654_ = l_Lean_Meta_mkLambdaFVars(v_ism1_628_, v_a_653_, v___x_629_, v___x_630_, v___x_629_, v___x_630_, v___x_631_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
if (lean_obj_tag(v___x_654_) == 0)
{
lean_object* v_a_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; size_t v_sz_660_; size_t v___x_661_; lean_object* v___x_662_; 
v_a_655_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_a_655_);
lean_dec_ref_known(v___x_654_, 1);
lean_inc(v___x_633_);
v___x_656_ = l_Lean_mkConst(v_name_632_, v___x_633_);
v___x_657_ = l_Lean_mkAppN(v___x_656_, v_params_634_);
v___x_658_ = l_Lean_Expr_app___override(v___x_657_, v_a_655_);
v___x_659_ = l_Lean_mkAppN(v___x_658_, v_ism1_628_);
v_sz_660_ = lean_array_size(v___x_635_);
v___x_661_ = ((size_t)0ULL);
lean_inc_ref(v_motive_625_);
lean_inc_ref(v_ism2_639_);
lean_inc_ref(v_alts_637_);
lean_inc_ref(v_params_634_);
v___x_662_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_636_, v_params_634_, v_alts_637_, v_numParams_638_, v_ism2_639_, v_motive_625_, v_val_640_, v_indName_641_, v___x_633_, v___x_642_, v___x_643_, v_sz_660_, v___x_661_, v___x_635_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
if (lean_obj_tag(v___x_662_) == 0)
{
lean_object* v_a_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
v_a_663_ = lean_ctor_get(v___x_662_, 0);
lean_inc(v_a_663_);
lean_dec_ref_known(v___x_662_, 1);
v___x_664_ = l_Lean_mkAppN(v___x_659_, v_a_663_);
lean_dec(v_a_663_);
lean_inc_ref(v_heq_645_);
v___x_665_ = l_Lean_Meta_mkEqSymm(v_heq_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
if (lean_obj_tag(v___x_665_) == 0)
{
lean_object* v_a_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; lean_object* v___x_676_; 
v_a_666_ = lean_ctor_get(v___x_665_, 0);
lean_inc(v_a_666_);
lean_dec_ref_known(v___x_665_, 1);
v___x_667_ = l_Lean_Expr_app___override(v___x_664_, v_a_666_);
v___x_668_ = lean_mk_empty_array_with_capacity(v___x_644_);
lean_inc_ref(v___x_668_);
v___x_669_ = lean_array_push(v___x_668_, v_motive_625_);
v___x_670_ = l_Array_append___redArg(v_params_634_, v___x_669_);
lean_dec_ref(v___x_669_);
v___x_671_ = l_Array_append___redArg(v___x_670_, v_ism1_628_);
v___x_672_ = l_Array_append___redArg(v___x_671_, v_ism2_639_);
lean_dec_ref(v_ism2_639_);
v___x_673_ = lean_array_push(v___x_668_, v_heq_645_);
v___x_674_ = l_Array_append___redArg(v___x_672_, v___x_673_);
lean_dec_ref(v___x_673_);
v___x_675_ = l_Array_append___redArg(v___x_674_, v_alts_637_);
lean_dec_ref(v_alts_637_);
v___x_676_ = l_Lean_Meta_mkLambdaFVars(v___x_675_, v___x_667_, v___x_629_, v___x_630_, v___x_629_, v___x_630_, v___x_631_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
lean_dec_ref(v___x_675_);
return v___x_676_;
}
else
{
lean_dec_ref(v___x_664_);
lean_dec_ref(v_heq_645_);
lean_dec_ref(v_ism2_639_);
lean_dec_ref(v_alts_637_);
lean_dec_ref(v_params_634_);
lean_dec_ref(v_motive_625_);
return v___x_665_;
}
}
else
{
lean_object* v_a_677_; lean_object* v___x_679_; uint8_t v_isShared_680_; uint8_t v_isSharedCheck_684_; 
lean_dec_ref(v___x_659_);
lean_dec_ref(v_heq_645_);
lean_dec_ref(v_ism2_639_);
lean_dec_ref(v_alts_637_);
lean_dec_ref(v_params_634_);
lean_dec_ref(v_motive_625_);
v_a_677_ = lean_ctor_get(v___x_662_, 0);
v_isSharedCheck_684_ = !lean_is_exclusive(v___x_662_);
if (v_isSharedCheck_684_ == 0)
{
v___x_679_ = v___x_662_;
v_isShared_680_ = v_isSharedCheck_684_;
goto v_resetjp_678_;
}
else
{
lean_inc(v_a_677_);
lean_dec(v___x_662_);
v___x_679_ = lean_box(0);
v_isShared_680_ = v_isSharedCheck_684_;
goto v_resetjp_678_;
}
v_resetjp_678_:
{
lean_object* v___x_682_; 
if (v_isShared_680_ == 0)
{
v___x_682_ = v___x_679_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_a_677_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
}
}
else
{
lean_dec_ref(v_heq_645_);
lean_dec_ref(v___x_643_);
lean_dec(v___x_642_);
lean_dec(v_indName_641_);
lean_dec_ref(v_val_640_);
lean_dec_ref(v_ism2_639_);
lean_dec(v_numParams_638_);
lean_dec_ref(v_alts_637_);
lean_dec(v_tail_636_);
lean_dec_ref(v___x_635_);
lean_dec_ref(v_params_634_);
lean_dec(v___x_633_);
lean_dec(v_name_632_);
lean_dec_ref(v_motive_625_);
return v___x_654_;
}
}
else
{
lean_dec_ref(v_heq_645_);
lean_dec_ref(v___x_643_);
lean_dec(v___x_642_);
lean_dec(v_indName_641_);
lean_dec_ref(v_val_640_);
lean_dec_ref(v_ism2_639_);
lean_dec(v_numParams_638_);
lean_dec_ref(v_alts_637_);
lean_dec(v_tail_636_);
lean_dec_ref(v___x_635_);
lean_dec_ref(v_params_634_);
lean_dec(v___x_633_);
lean_dec(v_name_632_);
lean_dec_ref(v_motive_625_);
return v___x_652_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0___boxed(lean_object** _args){
lean_object* v_motive_685_ = _args[0];
lean_object* v___x_686_ = _args[1];
lean_object* v_a_687_ = _args[2];
lean_object* v_ism1_688_ = _args[3];
lean_object* v___x_689_ = _args[4];
lean_object* v___x_690_ = _args[5];
lean_object* v___x_691_ = _args[6];
lean_object* v_name_692_ = _args[7];
lean_object* v___x_693_ = _args[8];
lean_object* v_params_694_ = _args[9];
lean_object* v___x_695_ = _args[10];
lean_object* v_tail_696_ = _args[11];
lean_object* v_alts_697_ = _args[12];
lean_object* v_numParams_698_ = _args[13];
lean_object* v_ism2_699_ = _args[14];
lean_object* v_val_700_ = _args[15];
lean_object* v_indName_701_ = _args[16];
lean_object* v___x_702_ = _args[17];
lean_object* v___x_703_ = _args[18];
lean_object* v___x_704_ = _args[19];
lean_object* v_heq_705_ = _args[20];
lean_object* v___y_706_ = _args[21];
lean_object* v___y_707_ = _args[22];
lean_object* v___y_708_ = _args[23];
lean_object* v___y_709_ = _args[24];
lean_object* v___y_710_ = _args[25];
_start:
{
uint8_t v___x_22646__boxed_711_; uint8_t v___x_22647__boxed_712_; uint8_t v___x_22648__boxed_713_; lean_object* v_res_714_; 
v___x_22646__boxed_711_ = lean_unbox(v___x_689_);
v___x_22647__boxed_712_ = lean_unbox(v___x_690_);
v___x_22648__boxed_713_ = lean_unbox(v___x_691_);
v_res_714_ = l_Lean_mkCasesOnSameCtorHet___lam__0(v_motive_685_, v___x_686_, v_a_687_, v_ism1_688_, v___x_22646__boxed_711_, v___x_22647__boxed_712_, v___x_22648__boxed_713_, v_name_692_, v___x_693_, v_params_694_, v___x_695_, v_tail_696_, v_alts_697_, v_numParams_698_, v_ism2_699_, v_val_700_, v_indName_701_, v___x_702_, v___x_703_, v___x_704_, v_heq_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_);
lean_dec(v___y_709_);
lean_dec_ref(v___y_708_);
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___x_704_);
lean_dec_ref(v_ism1_688_);
lean_dec_ref(v___x_686_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1(lean_object* v_indName_715_, lean_object* v_tail_716_, lean_object* v_params_717_, lean_object* v_ism1_718_, lean_object* v_ism2_719_, lean_object* v_motive_720_, lean_object* v___x_721_, uint8_t v___x_722_, uint8_t v___x_723_, uint8_t v___x_724_, lean_object* v_name_725_, lean_object* v___x_726_, lean_object* v___x_727_, lean_object* v_numParams_728_, lean_object* v_val_729_, lean_object* v___x_730_, lean_object* v___x_731_, lean_object* v_alts_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
lean_inc(v_indName_715_);
v___x_738_ = l_Lean_mkCtorIdxName(v_indName_715_);
lean_inc(v_tail_716_);
v___x_739_ = l_Lean_mkConst(v___x_738_, v_tail_716_);
lean_inc_ref_n(v_params_717_, 2);
v___x_740_ = l_Array_append___redArg(v_params_717_, v_ism1_718_);
lean_inc_ref(v___x_739_);
v___x_741_ = l_Lean_mkAppN(v___x_739_, v___x_740_);
lean_dec_ref(v___x_740_);
v___x_742_ = l_Array_append___redArg(v_params_717_, v_ism2_719_);
v___x_743_ = l_Lean_mkAppN(v___x_739_, v___x_742_);
lean_dec_ref(v___x_742_);
lean_inc_ref(v___x_743_);
lean_inc_ref(v___x_741_);
v___x_744_ = l_Lean_Meta_mkEq(v___x_741_, v___x_743_, v___y_733_, v___y_734_, v___y_735_, v___y_736_);
if (lean_obj_tag(v___x_744_) == 0)
{
lean_object* v_a_745_; lean_object* v___x_746_; 
v_a_745_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_a_745_);
lean_dec_ref_known(v___x_744_, 1);
lean_inc_ref(v___x_743_);
v___x_746_ = l_Lean_Meta_mkEq(v___x_743_, v___x_741_, v___y_733_, v___y_734_, v___y_735_, v___y_736_);
if (lean_obj_tag(v___x_746_) == 0)
{
lean_object* v_a_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___f_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v_a_747_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_a_747_);
lean_dec_ref_known(v___x_746_, 1);
v___x_748_ = lean_box(v___x_722_);
v___x_749_ = lean_box(v___x_723_);
v___x_750_ = lean_box(v___x_724_);
v___f_751_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__0___boxed), 26, 20);
lean_closure_set(v___f_751_, 0, v_motive_720_);
lean_closure_set(v___f_751_, 1, v___x_721_);
lean_closure_set(v___f_751_, 2, v_a_747_);
lean_closure_set(v___f_751_, 3, v_ism1_718_);
lean_closure_set(v___f_751_, 4, v___x_748_);
lean_closure_set(v___f_751_, 5, v___x_749_);
lean_closure_set(v___f_751_, 6, v___x_750_);
lean_closure_set(v___f_751_, 7, v_name_725_);
lean_closure_set(v___f_751_, 8, v___x_726_);
lean_closure_set(v___f_751_, 9, v_params_717_);
lean_closure_set(v___f_751_, 10, v___x_727_);
lean_closure_set(v___f_751_, 11, v_tail_716_);
lean_closure_set(v___f_751_, 12, v_alts_732_);
lean_closure_set(v___f_751_, 13, v_numParams_728_);
lean_closure_set(v___f_751_, 14, v_ism2_719_);
lean_closure_set(v___f_751_, 15, v_val_729_);
lean_closure_set(v___f_751_, 16, v_indName_715_);
lean_closure_set(v___f_751_, 17, v___x_730_);
lean_closure_set(v___f_751_, 18, v___x_743_);
lean_closure_set(v___f_751_, 19, v___x_731_);
v___x_752_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
v___x_753_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_752_, v_a_745_, v___f_751_, v___y_733_, v___y_734_, v___y_735_, v___y_736_);
return v___x_753_;
}
else
{
lean_dec(v_a_745_);
lean_dec_ref(v___x_743_);
lean_dec_ref(v_alts_732_);
lean_dec(v___x_731_);
lean_dec(v___x_730_);
lean_dec_ref(v_val_729_);
lean_dec(v_numParams_728_);
lean_dec_ref(v___x_727_);
lean_dec(v___x_726_);
lean_dec(v_name_725_);
lean_dec_ref(v___x_721_);
lean_dec_ref(v_motive_720_);
lean_dec_ref(v_ism2_719_);
lean_dec_ref(v_ism1_718_);
lean_dec_ref(v_params_717_);
lean_dec(v_tail_716_);
lean_dec(v_indName_715_);
return v___x_746_;
}
}
else
{
lean_dec_ref(v___x_743_);
lean_dec_ref(v___x_741_);
lean_dec_ref(v_alts_732_);
lean_dec(v___x_731_);
lean_dec(v___x_730_);
lean_dec_ref(v_val_729_);
lean_dec(v_numParams_728_);
lean_dec_ref(v___x_727_);
lean_dec(v___x_726_);
lean_dec(v_name_725_);
lean_dec_ref(v___x_721_);
lean_dec_ref(v_motive_720_);
lean_dec_ref(v_ism2_719_);
lean_dec_ref(v_ism1_718_);
lean_dec_ref(v_params_717_);
lean_dec(v_tail_716_);
lean_dec(v_indName_715_);
return v___x_744_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1___boxed(lean_object** _args){
lean_object* v_indName_754_ = _args[0];
lean_object* v_tail_755_ = _args[1];
lean_object* v_params_756_ = _args[2];
lean_object* v_ism1_757_ = _args[3];
lean_object* v_ism2_758_ = _args[4];
lean_object* v_motive_759_ = _args[5];
lean_object* v___x_760_ = _args[6];
lean_object* v___x_761_ = _args[7];
lean_object* v___x_762_ = _args[8];
lean_object* v___x_763_ = _args[9];
lean_object* v_name_764_ = _args[10];
lean_object* v___x_765_ = _args[11];
lean_object* v___x_766_ = _args[12];
lean_object* v_numParams_767_ = _args[13];
lean_object* v_val_768_ = _args[14];
lean_object* v___x_769_ = _args[15];
lean_object* v___x_770_ = _args[16];
lean_object* v_alts_771_ = _args[17];
lean_object* v___y_772_ = _args[18];
lean_object* v___y_773_ = _args[19];
lean_object* v___y_774_ = _args[20];
lean_object* v___y_775_ = _args[21];
lean_object* v___y_776_ = _args[22];
_start:
{
uint8_t v___x_22769__boxed_777_; uint8_t v___x_22770__boxed_778_; uint8_t v___x_22771__boxed_779_; lean_object* v_res_780_; 
v___x_22769__boxed_777_ = lean_unbox(v___x_761_);
v___x_22770__boxed_778_ = lean_unbox(v___x_762_);
v___x_22771__boxed_779_ = lean_unbox(v___x_763_);
v_res_780_ = l_Lean_mkCasesOnSameCtorHet___lam__1(v_indName_754_, v_tail_755_, v_params_756_, v_ism1_757_, v_ism2_758_, v_motive_759_, v___x_760_, v___x_22769__boxed_777_, v___x_22770__boxed_778_, v___x_22771__boxed_779_, v_name_764_, v___x_765_, v___x_766_, v_numParams_767_, v_val_768_, v___x_769_, v___x_770_, v_alts_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0(lean_object* v_snd_781_, lean_object* v_x_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_788_, 0, v_snd_781_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0___boxed(lean_object* v_snd_789_, lean_object* v_x_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_){
_start:
{
lean_object* v_res_796_; 
v_res_796_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0(v_snd_789_, v_x_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec_ref(v___y_791_);
lean_dec_ref(v_x_790_);
return v_res_796_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(size_t v_sz_797_, size_t v_i_798_, lean_object* v_bs_799_){
_start:
{
uint8_t v___x_800_; 
v___x_800_ = lean_usize_dec_lt(v_i_798_, v_sz_797_);
if (v___x_800_ == 0)
{
return v_bs_799_;
}
else
{
lean_object* v_v_801_; lean_object* v_fst_802_; lean_object* v_snd_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_817_; 
v_v_801_ = lean_array_uget(v_bs_799_, v_i_798_);
v_fst_802_ = lean_ctor_get(v_v_801_, 0);
v_snd_803_ = lean_ctor_get(v_v_801_, 1);
v_isSharedCheck_817_ = !lean_is_exclusive(v_v_801_);
if (v_isSharedCheck_817_ == 0)
{
v___x_805_ = v_v_801_;
v_isShared_806_ = v_isSharedCheck_817_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_snd_803_);
lean_inc(v_fst_802_);
lean_dec(v_v_801_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_817_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_807_; lean_object* v_bs_x27_808_; lean_object* v___f_809_; lean_object* v___x_811_; 
v___x_807_ = lean_unsigned_to_nat(0u);
v_bs_x27_808_ = lean_array_uset(v_bs_799_, v_i_798_, v___x_807_);
v___f_809_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___lam__0___boxed), 7, 1);
lean_closure_set(v___f_809_, 0, v_snd_803_);
if (v_isShared_806_ == 0)
{
lean_ctor_set(v___x_805_, 1, v___f_809_);
v___x_811_ = v___x_805_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v_fst_802_);
lean_ctor_set(v_reuseFailAlloc_816_, 1, v___f_809_);
v___x_811_ = v_reuseFailAlloc_816_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
size_t v___x_812_; size_t v___x_813_; lean_object* v___x_814_; 
v___x_812_ = ((size_t)1ULL);
v___x_813_ = lean_usize_add(v_i_798_, v___x_812_);
v___x_814_ = lean_array_uset(v_bs_x27_808_, v_i_798_, v___x_811_);
v_i_798_ = v___x_813_;
v_bs_799_ = v___x_814_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8___boxed(lean_object* v_sz_818_, lean_object* v_i_819_, lean_object* v_bs_820_){
_start:
{
size_t v_sz_boxed_821_; size_t v_i_boxed_822_; lean_object* v_res_823_; 
v_sz_boxed_821_ = lean_unbox_usize(v_sz_818_);
lean_dec(v_sz_818_);
v_i_boxed_822_ = lean_unbox_usize(v_i_819_);
lean_dec(v_i_819_);
v_res_823_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_boxed_821_, v_i_boxed_822_, v_bs_820_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0(lean_object* v___x_824_, lean_object* v___x_825_, lean_object* v_a_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
lean_object* v___x_21872__overap_832_; lean_object* v___x_833_; 
v___x_21872__overap_832_ = l_instInhabitedOfMonad___redArg(v___x_824_, v___x_825_);
lean_inc(v___y_830_);
lean_inc_ref(v___y_829_);
lean_inc(v___y_828_);
lean_inc_ref(v___y_827_);
v___x_833_ = lean_apply_5(v___x_21872__overap_832_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, lean_box(0));
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed(lean_object* v___x_834_, lean_object* v___x_835_, lean_object* v_a_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0(v___x_834_, v___x_835_, v_a_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_);
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec_ref(v_a_836_);
return v_res_842_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0(void){
_start:
{
lean_object* v___x_843_; 
v___x_843_ = l_instMonadEIO___redArg();
return v___x_843_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1(void){
_start:
{
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__0);
v___x_845_ = l_StateRefT_x27_instMonad___redArg(v___x_844_);
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1___boxed(lean_object* v_acc_850_, lean_object* v_declInfos_851_, lean_object* v_k_852_, lean_object* v_kind_853_, lean_object* v_x_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_){
_start:
{
uint8_t v_kind_boxed_860_; lean_object* v_res_861_; 
v_kind_boxed_860_ = lean_unbox(v_kind_853_);
v_res_861_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1(v_acc_850_, v_declInfos_851_, v_k_852_, v_kind_boxed_860_, v_x_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec_ref(v___y_855_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(lean_object* v_declInfos_862_, lean_object* v_k_863_, uint8_t v_kind_864_, lean_object* v_acc_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v___x_871_; lean_object* v_toApplicative_872_; lean_object* v_toFunctor_873_; lean_object* v_toSeq_874_; lean_object* v_toSeqLeft_875_; lean_object* v_toSeqRight_876_; lean_object* v___f_877_; lean_object* v___f_878_; lean_object* v___f_879_; lean_object* v___f_880_; lean_object* v___x_881_; lean_object* v___f_882_; lean_object* v___f_883_; lean_object* v___f_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v_toApplicative_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_938_; 
v___x_871_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1);
v_toApplicative_872_ = lean_ctor_get(v___x_871_, 0);
v_toFunctor_873_ = lean_ctor_get(v_toApplicative_872_, 0);
v_toSeq_874_ = lean_ctor_get(v_toApplicative_872_, 2);
v_toSeqLeft_875_ = lean_ctor_get(v_toApplicative_872_, 3);
v_toSeqRight_876_ = lean_ctor_get(v_toApplicative_872_, 4);
v___f_877_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2));
v___f_878_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3));
lean_inc_ref_n(v_toFunctor_873_, 2);
v___f_879_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_879_, 0, v_toFunctor_873_);
v___f_880_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_880_, 0, v_toFunctor_873_);
v___x_881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_881_, 0, v___f_879_);
lean_ctor_set(v___x_881_, 1, v___f_880_);
lean_inc(v_toSeqRight_876_);
v___f_882_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_882_, 0, v_toSeqRight_876_);
lean_inc(v_toSeqLeft_875_);
v___f_883_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_883_, 0, v_toSeqLeft_875_);
lean_inc(v_toSeq_874_);
v___f_884_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_884_, 0, v_toSeq_874_);
v___x_885_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_885_, 0, v___x_881_);
lean_ctor_set(v___x_885_, 1, v___f_877_);
lean_ctor_set(v___x_885_, 2, v___f_884_);
lean_ctor_set(v___x_885_, 3, v___f_883_);
lean_ctor_set(v___x_885_, 4, v___f_882_);
v___x_886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_885_);
lean_ctor_set(v___x_886_, 1, v___f_878_);
v___x_887_ = l_StateRefT_x27_instMonad___redArg(v___x_886_);
v_toApplicative_888_ = lean_ctor_get(v___x_887_, 0);
v_isSharedCheck_938_ = !lean_is_exclusive(v___x_887_);
if (v_isSharedCheck_938_ == 0)
{
lean_object* v_unused_939_; 
v_unused_939_ = lean_ctor_get(v___x_887_, 1);
lean_dec(v_unused_939_);
v___x_890_ = v___x_887_;
v_isShared_891_ = v_isSharedCheck_938_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_toApplicative_888_);
lean_dec(v___x_887_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_938_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v_toFunctor_892_; lean_object* v_toSeq_893_; lean_object* v_toSeqLeft_894_; lean_object* v_toSeqRight_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_936_; 
v_toFunctor_892_ = lean_ctor_get(v_toApplicative_888_, 0);
v_toSeq_893_ = lean_ctor_get(v_toApplicative_888_, 2);
v_toSeqLeft_894_ = lean_ctor_get(v_toApplicative_888_, 3);
v_toSeqRight_895_ = lean_ctor_get(v_toApplicative_888_, 4);
v_isSharedCheck_936_ = !lean_is_exclusive(v_toApplicative_888_);
if (v_isSharedCheck_936_ == 0)
{
lean_object* v_unused_937_; 
v_unused_937_ = lean_ctor_get(v_toApplicative_888_, 1);
lean_dec(v_unused_937_);
v___x_897_ = v_toApplicative_888_;
v_isShared_898_ = v_isSharedCheck_936_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_toSeqRight_895_);
lean_inc(v_toSeqLeft_894_);
lean_inc(v_toSeq_893_);
lean_inc(v_toFunctor_892_);
lean_dec(v_toApplicative_888_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_936_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___f_899_; lean_object* v___f_900_; lean_object* v___f_901_; lean_object* v___f_902_; lean_object* v___x_903_; lean_object* v___f_904_; lean_object* v___f_905_; lean_object* v___f_906_; lean_object* v___x_908_; 
v___f_899_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4));
v___f_900_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5));
lean_inc_ref(v_toFunctor_892_);
v___f_901_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_901_, 0, v_toFunctor_892_);
v___f_902_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_902_, 0, v_toFunctor_892_);
v___x_903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_903_, 0, v___f_901_);
lean_ctor_set(v___x_903_, 1, v___f_902_);
v___f_904_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_904_, 0, v_toSeqRight_895_);
v___f_905_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_905_, 0, v_toSeqLeft_894_);
v___f_906_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_906_, 0, v_toSeq_893_);
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 4, v___f_904_);
lean_ctor_set(v___x_897_, 3, v___f_905_);
lean_ctor_set(v___x_897_, 2, v___f_906_);
lean_ctor_set(v___x_897_, 1, v___f_899_);
lean_ctor_set(v___x_897_, 0, v___x_903_);
v___x_908_ = v___x_897_;
goto v_reusejp_907_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v___x_903_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v___f_899_);
lean_ctor_set(v_reuseFailAlloc_935_, 2, v___f_906_);
lean_ctor_set(v_reuseFailAlloc_935_, 3, v___f_905_);
lean_ctor_set(v_reuseFailAlloc_935_, 4, v___f_904_);
v___x_908_ = v_reuseFailAlloc_935_;
goto v_reusejp_907_;
}
v_reusejp_907_:
{
lean_object* v___x_910_; 
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 1, v___f_900_);
lean_ctor_set(v___x_890_, 0, v___x_908_);
v___x_910_ = v___x_890_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_934_; 
v_reuseFailAlloc_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_934_, 0, v___x_908_);
lean_ctor_set(v_reuseFailAlloc_934_, 1, v___f_900_);
v___x_910_ = v_reuseFailAlloc_934_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
lean_object* v___x_911_; lean_object* v___x_912_; uint8_t v___x_913_; 
v___x_911_ = lean_array_get_size(v_acc_865_);
v___x_912_ = lean_array_get_size(v_declInfos_862_);
v___x_913_ = lean_nat_dec_lt(v___x_911_, v___x_912_);
if (v___x_913_ == 0)
{
lean_object* v___x_914_; 
lean_dec_ref(v___x_910_);
lean_dec_ref(v_declInfos_862_);
lean_inc(v___y_869_);
lean_inc_ref(v___y_868_);
lean_inc(v___y_867_);
lean_inc_ref(v___y_866_);
v___x_914_ = lean_apply_6(v_k_863_, v_acc_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, lean_box(0));
return v___x_914_;
}
else
{
lean_object* v___x_915_; uint8_t v___x_916_; lean_object* v___x_917_; lean_object* v___f_918_; lean_object* v___f_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v_snd_924_; lean_object* v_fst_925_; lean_object* v_fst_926_; lean_object* v_snd_927_; lean_object* v___x_928_; lean_object* v___f_929_; lean_object* v___x_930_; 
v___x_915_ = lean_box(0);
v___x_916_ = 0;
v___x_917_ = l_Lean_instInhabitedExpr;
v___f_918_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed), 8, 2);
lean_closure_set(v___f_918_, 0, v___x_910_);
lean_closure_set(v___f_918_, 1, v___x_917_);
v___f_919_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_919_, 0, v___f_918_);
v___x_920_ = lean_box(v___x_916_);
v___x_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_920_);
lean_ctor_set(v___x_921_, 1, v___f_919_);
v___x_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_922_, 0, v___x_915_);
lean_ctor_set(v___x_922_, 1, v___x_921_);
v___x_923_ = lean_array_get(v___x_922_, v_declInfos_862_, v___x_911_);
lean_dec_ref_known(v___x_922_, 2);
v_snd_924_ = lean_ctor_get(v___x_923_, 1);
lean_inc(v_snd_924_);
v_fst_925_ = lean_ctor_get(v___x_923_, 0);
lean_inc(v_fst_925_);
lean_dec(v___x_923_);
v_fst_926_ = lean_ctor_get(v_snd_924_, 0);
lean_inc(v_fst_926_);
v_snd_927_ = lean_ctor_get(v_snd_924_, 1);
lean_inc(v_snd_927_);
lean_dec(v_snd_924_);
v___x_928_ = lean_box(v_kind_864_);
lean_inc_ref(v_acc_865_);
v___f_929_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1___boxed), 10, 4);
lean_closure_set(v___f_929_, 0, v_acc_865_);
lean_closure_set(v___f_929_, 1, v_declInfos_862_);
lean_closure_set(v___f_929_, 2, v_k_863_);
lean_closure_set(v___f_929_, 3, v___x_928_);
lean_inc(v___y_869_);
lean_inc_ref(v___y_868_);
lean_inc(v___y_867_);
lean_inc_ref(v___y_866_);
v___x_930_ = lean_apply_6(v_snd_927_, v_acc_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_, lean_box(0));
if (lean_obj_tag(v___x_930_) == 0)
{
lean_object* v_a_931_; uint8_t v___x_932_; lean_object* v___x_933_; 
v_a_931_ = lean_ctor_get(v___x_930_, 0);
lean_inc(v_a_931_);
lean_dec_ref_known(v___x_930_, 1);
v___x_932_ = lean_unbox(v_fst_926_);
lean_dec(v_fst_926_);
v___x_933_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_fst_925_, v___x_932_, v_a_931_, v___f_929_, v_kind_864_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
return v___x_933_;
}
else
{
lean_dec_ref(v___f_929_);
lean_dec(v_fst_926_);
lean_dec(v_fst_925_);
return v___x_930_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__1(lean_object* v_acc_940_, lean_object* v_declInfos_941_, lean_object* v_k_942_, uint8_t v_kind_943_, lean_object* v_x_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_950_ = lean_array_push(v_acc_940_, v_x_944_);
v___x_951_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_941_, v_k_942_, v_kind_943_, v___x_950_, v___y_945_, v___y_946_, v___y_947_, v___y_948_);
return v___x_951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___boxed(lean_object* v_declInfos_952_, lean_object* v_k_953_, lean_object* v_kind_954_, lean_object* v_acc_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
uint8_t v_kind_boxed_961_; lean_object* v_res_962_; 
v_kind_boxed_961_ = lean_unbox(v_kind_954_);
v_res_962_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_952_, v_k_953_, v_kind_boxed_961_, v_acc_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_);
lean_dec(v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec(v___y_957_);
lean_dec_ref(v___y_956_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(lean_object* v_declInfos_965_, lean_object* v_k_966_, uint8_t v_kind_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v___x_973_; lean_object* v___x_974_; 
v___x_973_ = ((lean_object*)(l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___closed__0));
v___x_974_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24(v_declInfos_965_, v_k_966_, v_kind_967_, v___x_973_, v___y_968_, v___y_969_, v___y_970_, v___y_971_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___boxed(lean_object* v_declInfos_975_, lean_object* v_k_976_, lean_object* v_kind_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
uint8_t v_kind_boxed_983_; lean_object* v_res_984_; 
v_kind_boxed_983_ = lean_unbox(v_kind_977_);
v_res_984_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(v_declInfos_975_, v_k_976_, v_kind_boxed_983_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
lean_dec(v___y_979_);
lean_dec_ref(v___y_978_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(size_t v_sz_985_, size_t v_i_986_, lean_object* v_bs_987_){
_start:
{
uint8_t v___x_988_; 
v___x_988_ = lean_usize_dec_lt(v_i_986_, v_sz_985_);
if (v___x_988_ == 0)
{
return v_bs_987_;
}
else
{
lean_object* v_v_989_; lean_object* v_fst_990_; lean_object* v_snd_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1007_; 
v_v_989_ = lean_array_uget(v_bs_987_, v_i_986_);
v_fst_990_ = lean_ctor_get(v_v_989_, 0);
v_snd_991_ = lean_ctor_get(v_v_989_, 1);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_v_989_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_993_ = v_v_989_;
v_isShared_994_ = v_isSharedCheck_1007_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_snd_991_);
lean_inc(v_fst_990_);
lean_dec(v_v_989_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1007_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___x_995_; lean_object* v_bs_x27_996_; uint8_t v___x_997_; lean_object* v___x_998_; lean_object* v___x_1000_; 
v___x_995_ = lean_unsigned_to_nat(0u);
v_bs_x27_996_ = lean_array_uset(v_bs_987_, v_i_986_, v___x_995_);
v___x_997_ = 0;
v___x_998_ = lean_box(v___x_997_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 0, v___x_998_);
v___x_1000_ = v___x_993_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v___x_998_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_snd_991_);
v___x_1000_ = v_reuseFailAlloc_1006_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
lean_object* v___x_1001_; size_t v___x_1002_; size_t v___x_1003_; lean_object* v___x_1004_; 
v___x_1001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1001_, 0, v_fst_990_);
lean_ctor_set(v___x_1001_, 1, v___x_1000_);
v___x_1002_ = ((size_t)1ULL);
v___x_1003_ = lean_usize_add(v_i_986_, v___x_1002_);
v___x_1004_ = lean_array_uset(v_bs_x27_996_, v_i_986_, v___x_1001_);
v_i_986_ = v___x_1003_;
v_bs_987_ = v___x_1004_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16___boxed(lean_object* v_sz_1008_, lean_object* v_i_1009_, lean_object* v_bs_1010_){
_start:
{
size_t v_sz_boxed_1011_; size_t v_i_boxed_1012_; lean_object* v_res_1013_; 
v_sz_boxed_1011_ = lean_unbox_usize(v_sz_1008_);
lean_dec(v_sz_1008_);
v_i_boxed_1012_ = lean_unbox_usize(v_i_1009_);
lean_dec(v_i_1009_);
v_res_1013_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_boxed_1011_, v_i_boxed_1012_, v_bs_1010_);
return v_res_1013_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(lean_object* v_declInfos_1014_, lean_object* v_k_1015_, uint8_t v_kind_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_){
_start:
{
size_t v_sz_1022_; size_t v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v_sz_1022_ = lean_array_size(v_declInfos_1014_);
v___x_1023_ = ((size_t)0ULL);
v___x_1024_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_1022_, v___x_1023_, v_declInfos_1014_);
v___x_1025_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17(v___x_1024_, v_k_1015_, v_kind_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9___boxed(lean_object* v_declInfos_1026_, lean_object* v_k_1027_, lean_object* v_kind_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
uint8_t v_kind_boxed_1034_; lean_object* v_res_1035_; 
v_kind_boxed_1034_ = lean_unbox(v_kind_1028_);
v_res_1035_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(v_declInfos_1026_, v_k_1027_, v_kind_boxed_1034_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(lean_object* v_declInfos_1036_, lean_object* v_k_1037_, uint8_t v_kind_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
size_t v_sz_1044_; size_t v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v_sz_1044_ = lean_array_size(v_declInfos_1036_);
v___x_1045_ = ((size_t)0ULL);
v___x_1046_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_1044_, v___x_1045_, v_declInfos_1036_);
v___x_1047_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9(v___x_1046_, v_k_1037_, v_kind_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7___boxed(lean_object* v_declInfos_1048_, lean_object* v_k_1049_, lean_object* v_kind_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
uint8_t v_kind_boxed_1056_; lean_object* v_res_1057_; 
v_kind_boxed_1056_ = lean_unbox(v_kind_1050_);
v_res_1057_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(v_declInfos_1048_, v_k_1049_, v_kind_boxed_1056_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(lean_object* v___x_1059_, lean_object* v_dummy_1060_, lean_object* v___x_1061_, lean_object* v___x_1062_, lean_object* v___x_1063_, lean_object* v_motive_1064_, lean_object* v_zs1_1065_, uint8_t v___x_1066_, uint8_t v___x_1067_, uint8_t v___x_1068_, lean_object* v_v_1069_, lean_object* v___x_1070_, lean_object* v_zs2_1071_, lean_object* v_ctorRet2_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; 
v___x_1078_ = l_Lean_mkAppN(v___x_1059_, v_zs2_1071_);
v___x_1079_ = lean_whnf(v_ctorRet2_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
if (lean_obj_tag(v___x_1079_) == 0)
{
lean_object* v_a_1080_; lean_object* v_nargs_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v_a_1080_ = lean_ctor_get(v___x_1079_, 0);
lean_inc(v_a_1080_);
lean_dec_ref_known(v___x_1079_, 1);
v_nargs_1081_ = l_Lean_Expr_getAppNumArgs(v_a_1080_);
lean_inc(v_nargs_1081_);
v___x_1082_ = lean_mk_array(v_nargs_1081_, v_dummy_1060_);
v___x_1083_ = lean_nat_sub(v_nargs_1081_, v___x_1061_);
lean_dec(v_nargs_1081_);
v___x_1084_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_1080_, v___x_1082_, v___x_1083_);
v___x_1085_ = lean_array_get_size(v___x_1084_);
v___x_1086_ = l_Array_toSubarray___redArg(v___x_1084_, v___x_1062_, v___x_1085_);
v___x_1087_ = l_Subarray_copy___redArg(v___x_1086_);
v___x_1088_ = lean_array_push(v___x_1087_, v___x_1078_);
v___x_1089_ = l_Array_append___redArg(v___x_1063_, v___x_1088_);
lean_dec_ref(v___x_1088_);
v___x_1090_ = l_Lean_mkAppN(v_motive_1064_, v___x_1089_);
lean_dec_ref(v___x_1089_);
v___x_1091_ = l_Array_append___redArg(v_zs1_1065_, v_zs2_1071_);
v___x_1092_ = l_Lean_Meta_mkForallFVars(v___x_1091_, v___x_1090_, v___x_1066_, v___x_1067_, v___x_1067_, v___x_1068_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
lean_dec_ref(v___x_1091_);
if (lean_obj_tag(v___x_1092_) == 0)
{
lean_object* v_a_1093_; lean_object* v___x_1095_; uint8_t v_isShared_1096_; uint8_t v_isSharedCheck_1112_; 
v_a_1093_ = lean_ctor_get(v___x_1092_, 0);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1092_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1095_ = v___x_1092_;
v_isShared_1096_ = v_isSharedCheck_1112_;
goto v_resetjp_1094_;
}
else
{
lean_inc(v_a_1093_);
lean_dec(v___x_1092_);
v___x_1095_ = lean_box(0);
v_isShared_1096_ = v_isSharedCheck_1112_;
goto v_resetjp_1094_;
}
v_resetjp_1094_:
{
lean_object* v___y_1098_; 
if (lean_obj_tag(v_v_1069_) == 1)
{
lean_object* v_str_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v_str_1103_ = lean_ctor_get(v_v_1069_, 1);
lean_inc_ref(v_str_1103_);
lean_dec_ref_known(v_v_1069_, 2);
v___x_1104_ = lean_box(0);
v___x_1105_ = l_Lean_Name_str___override(v___x_1104_, v_str_1103_);
v___y_1098_ = v___x_1105_;
goto v___jp_1097_;
}
else
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
lean_dec(v_v_1069_);
v___x_1106_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0));
v___x_1107_ = lean_nat_add(v___x_1070_, v___x_1061_);
v___x_1108_ = l_Nat_reprFast(v___x_1107_);
lean_dec(v___x_1107_);
v___x_1109_ = lean_string_append(v___x_1106_, v___x_1108_);
lean_dec_ref(v___x_1108_);
v___x_1110_ = lean_box(0);
v___x_1111_ = l_Lean_Name_str___override(v___x_1110_, v___x_1109_);
v___y_1098_ = v___x_1111_;
goto v___jp_1097_;
}
v___jp_1097_:
{
lean_object* v___x_1099_; lean_object* v___x_1101_; 
v___x_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___y_1098_);
lean_ctor_set(v___x_1099_, 1, v_a_1093_);
if (v_isShared_1096_ == 0)
{
lean_ctor_set(v___x_1095_, 0, v___x_1099_);
v___x_1101_ = v___x_1095_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v___x_1099_);
v___x_1101_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
return v___x_1101_;
}
}
}
}
else
{
lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1120_; 
lean_dec(v_v_1069_);
v_a_1113_ = lean_ctor_get(v___x_1092_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1092_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1115_ = v___x_1092_;
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1092_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
else
{
lean_object* v_a_1121_; lean_object* v___x_1123_; uint8_t v_isShared_1124_; uint8_t v_isSharedCheck_1128_; 
lean_dec_ref(v___x_1078_);
lean_dec(v_v_1069_);
lean_dec_ref(v_zs1_1065_);
lean_dec_ref(v_motive_1064_);
lean_dec_ref(v___x_1063_);
lean_dec(v___x_1062_);
lean_dec_ref(v_dummy_1060_);
v_a_1121_ = lean_ctor_get(v___x_1079_, 0);
v_isSharedCheck_1128_ = !lean_is_exclusive(v___x_1079_);
if (v_isSharedCheck_1128_ == 0)
{
v___x_1123_ = v___x_1079_;
v_isShared_1124_ = v_isSharedCheck_1128_;
goto v_resetjp_1122_;
}
else
{
lean_inc(v_a_1121_);
lean_dec(v___x_1079_);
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
v_reuseFailAlloc_1127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_a_1121_);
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_1129_ = _args[0];
lean_object* v_dummy_1130_ = _args[1];
lean_object* v___x_1131_ = _args[2];
lean_object* v___x_1132_ = _args[3];
lean_object* v___x_1133_ = _args[4];
lean_object* v_motive_1134_ = _args[5];
lean_object* v_zs1_1135_ = _args[6];
lean_object* v___x_1136_ = _args[7];
lean_object* v___x_1137_ = _args[8];
lean_object* v___x_1138_ = _args[9];
lean_object* v_v_1139_ = _args[10];
lean_object* v___x_1140_ = _args[11];
lean_object* v_zs2_1141_ = _args[12];
lean_object* v_ctorRet2_1142_ = _args[13];
lean_object* v___y_1143_ = _args[14];
lean_object* v___y_1144_ = _args[15];
lean_object* v___y_1145_ = _args[16];
lean_object* v___y_1146_ = _args[17];
lean_object* v___y_1147_ = _args[18];
_start:
{
uint8_t v___x_23208__boxed_1148_; uint8_t v___x_23209__boxed_1149_; uint8_t v___x_23210__boxed_1150_; lean_object* v_res_1151_; 
v___x_23208__boxed_1148_ = lean_unbox(v___x_1136_);
v___x_23209__boxed_1149_ = lean_unbox(v___x_1137_);
v___x_23210__boxed_1150_ = lean_unbox(v___x_1138_);
v_res_1151_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(v___x_1129_, v_dummy_1130_, v___x_1131_, v___x_1132_, v___x_1133_, v_motive_1134_, v_zs1_1135_, v___x_23208__boxed_1148_, v___x_23209__boxed_1149_, v___x_23210__boxed_1150_, v_v_1139_, v___x_1140_, v_zs2_1141_, v_ctorRet2_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_);
lean_dec(v___y_1146_);
lean_dec_ref(v___y_1145_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
lean_dec_ref(v_zs2_1141_);
lean_dec(v___x_1140_);
lean_dec(v___x_1131_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(lean_object* v___x_1152_, lean_object* v___x_1153_, lean_object* v___x_1154_, lean_object* v_motive_1155_, uint8_t v___x_1156_, uint8_t v___x_1157_, uint8_t v___x_1158_, lean_object* v_v_1159_, lean_object* v___x_1160_, lean_object* v_a_1161_, lean_object* v_zs1_1162_, lean_object* v_ctorRet1_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; 
lean_inc_ref(v___x_1152_);
v___x_1169_ = l_Lean_mkAppN(v___x_1152_, v_zs1_1162_);
v___x_1170_ = lean_whnf(v_ctorRet1_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
if (lean_obj_tag(v___x_1170_) == 0)
{
lean_object* v_a_1171_; lean_object* v_dummy_1172_; lean_object* v_nargs_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___f_1184_; lean_object* v___x_1185_; 
v_a_1171_ = lean_ctor_get(v___x_1170_, 0);
lean_inc(v_a_1171_);
lean_dec_ref_known(v___x_1170_, 1);
v_dummy_1172_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___lam__2___closed__0);
v_nargs_1173_ = l_Lean_Expr_getAppNumArgs(v_a_1171_);
lean_inc(v_nargs_1173_);
v___x_1174_ = lean_mk_array(v_nargs_1173_, v_dummy_1172_);
v___x_1175_ = lean_nat_sub(v_nargs_1173_, v___x_1153_);
lean_dec(v_nargs_1173_);
v___x_1176_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_1171_, v___x_1174_, v___x_1175_);
v___x_1177_ = lean_array_get_size(v___x_1176_);
lean_inc(v___x_1154_);
v___x_1178_ = l_Array_toSubarray___redArg(v___x_1176_, v___x_1154_, v___x_1177_);
v___x_1179_ = l_Subarray_copy___redArg(v___x_1178_);
v___x_1180_ = lean_array_push(v___x_1179_, v___x_1169_);
v___x_1181_ = lean_box(v___x_1156_);
v___x_1182_ = lean_box(v___x_1157_);
v___x_1183_ = lean_box(v___x_1158_);
v___f_1184_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed), 19, 12);
lean_closure_set(v___f_1184_, 0, v___x_1152_);
lean_closure_set(v___f_1184_, 1, v_dummy_1172_);
lean_closure_set(v___f_1184_, 2, v___x_1153_);
lean_closure_set(v___f_1184_, 3, v___x_1154_);
lean_closure_set(v___f_1184_, 4, v___x_1180_);
lean_closure_set(v___f_1184_, 5, v_motive_1155_);
lean_closure_set(v___f_1184_, 6, v_zs1_1162_);
lean_closure_set(v___f_1184_, 7, v___x_1181_);
lean_closure_set(v___f_1184_, 8, v___x_1182_);
lean_closure_set(v___f_1184_, 9, v___x_1183_);
lean_closure_set(v___f_1184_, 10, v_v_1159_);
lean_closure_set(v___f_1184_, 11, v___x_1160_);
v___x_1185_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_1161_, v___f_1184_, v___x_1156_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
return v___x_1185_;
}
else
{
lean_object* v_a_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1193_; 
lean_dec_ref(v___x_1169_);
lean_dec_ref(v_zs1_1162_);
lean_dec_ref(v_a_1161_);
lean_dec(v___x_1160_);
lean_dec(v_v_1159_);
lean_dec_ref(v_motive_1155_);
lean_dec(v___x_1154_);
lean_dec(v___x_1153_);
lean_dec_ref(v___x_1152_);
v_a_1186_ = lean_ctor_get(v___x_1170_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v___x_1170_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1188_ = v___x_1170_;
v_isShared_1189_ = v_isSharedCheck_1193_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_a_1186_);
lean_dec(v___x_1170_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1193_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1191_; 
if (v_isShared_1189_ == 0)
{
v___x_1191_ = v___x_1188_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_a_1186_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
return v___x_1191_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_1194_ = _args[0];
lean_object* v___x_1195_ = _args[1];
lean_object* v___x_1196_ = _args[2];
lean_object* v_motive_1197_ = _args[3];
lean_object* v___x_1198_ = _args[4];
lean_object* v___x_1199_ = _args[5];
lean_object* v___x_1200_ = _args[6];
lean_object* v_v_1201_ = _args[7];
lean_object* v___x_1202_ = _args[8];
lean_object* v_a_1203_ = _args[9];
lean_object* v_zs1_1204_ = _args[10];
lean_object* v_ctorRet1_1205_ = _args[11];
lean_object* v___y_1206_ = _args[12];
lean_object* v___y_1207_ = _args[13];
lean_object* v___y_1208_ = _args[14];
lean_object* v___y_1209_ = _args[15];
lean_object* v___y_1210_ = _args[16];
_start:
{
uint8_t v___x_23349__boxed_1211_; uint8_t v___x_23350__boxed_1212_; uint8_t v___x_23351__boxed_1213_; lean_object* v_res_1214_; 
v___x_23349__boxed_1211_ = lean_unbox(v___x_1198_);
v___x_23350__boxed_1212_ = lean_unbox(v___x_1199_);
v___x_23351__boxed_1213_ = lean_unbox(v___x_1200_);
v_res_1214_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(v___x_1194_, v___x_1195_, v___x_1196_, v_motive_1197_, v___x_23349__boxed_1211_, v___x_23350__boxed_1212_, v___x_23351__boxed_1213_, v_v_1201_, v___x_1202_, v_a_1203_, v_zs1_1204_, v_ctorRet1_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
lean_dec(v___y_1209_);
lean_dec_ref(v___y_1208_);
lean_dec(v___y_1207_);
lean_dec_ref(v___y_1206_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(lean_object* v_tail_1215_, lean_object* v_params_1216_, lean_object* v___x_1217_, lean_object* v_motive_1218_, size_t v_sz_1219_, size_t v_i_1220_, lean_object* v_bs_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
uint8_t v___x_1227_; 
v___x_1227_ = lean_usize_dec_lt(v_i_1220_, v_sz_1219_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; 
lean_dec_ref(v_motive_1218_);
lean_dec(v___x_1217_);
lean_dec(v_tail_1215_);
v___x_1228_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1228_, 0, v_bs_1221_);
return v___x_1228_;
}
else
{
uint8_t v___x_1229_; uint8_t v___x_1230_; lean_object* v___x_1231_; lean_object* v_v_1232_; lean_object* v___x_1233_; lean_object* v_bs_x27_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1229_ = 0;
v___x_1230_ = 1;
v___x_1231_ = lean_unsigned_to_nat(1u);
v_v_1232_ = lean_array_uget(v_bs_1221_, v_i_1220_);
v___x_1233_ = lean_unsigned_to_nat(0u);
v_bs_x27_1234_ = lean_array_uset(v_bs_1221_, v_i_1220_, v___x_1233_);
v___x_1235_ = lean_usize_to_nat(v_i_1220_);
lean_inc(v_tail_1215_);
lean_inc(v_v_1232_);
v___x_1236_ = l_Lean_mkConst(v_v_1232_, v_tail_1215_);
v___x_1237_ = l_Lean_mkAppN(v___x_1236_, v_params_1216_);
lean_inc_ref(v___x_1237_);
v___x_1238_ = lean_infer_type(v___x_1237_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
if (lean_obj_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___f_1243_; lean_object* v___x_1244_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
lean_inc_n(v_a_1239_, 2);
lean_dec_ref_known(v___x_1238_, 1);
v___x_1240_ = lean_box(v___x_1229_);
v___x_1241_ = lean_box(v___x_1227_);
v___x_1242_ = lean_box(v___x_1230_);
lean_inc_ref(v_motive_1218_);
lean_inc(v___x_1217_);
v___f_1243_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed), 17, 10);
lean_closure_set(v___f_1243_, 0, v___x_1237_);
lean_closure_set(v___f_1243_, 1, v___x_1231_);
lean_closure_set(v___f_1243_, 2, v___x_1217_);
lean_closure_set(v___f_1243_, 3, v_motive_1218_);
lean_closure_set(v___f_1243_, 4, v___x_1240_);
lean_closure_set(v___f_1243_, 5, v___x_1241_);
lean_closure_set(v___f_1243_, 6, v___x_1242_);
lean_closure_set(v___f_1243_, 7, v_v_1232_);
lean_closure_set(v___f_1243_, 8, v___x_1235_);
lean_closure_set(v___f_1243_, 9, v_a_1239_);
v___x_1244_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_1239_, v___f_1243_, v___x_1229_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
if (lean_obj_tag(v___x_1244_) == 0)
{
lean_object* v_a_1245_; size_t v___x_1246_; size_t v___x_1247_; lean_object* v___x_1248_; 
v_a_1245_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_a_1245_);
lean_dec_ref_known(v___x_1244_, 1);
v___x_1246_ = ((size_t)1ULL);
v___x_1247_ = lean_usize_add(v_i_1220_, v___x_1246_);
v___x_1248_ = lean_array_uset(v_bs_x27_1234_, v_i_1220_, v_a_1245_);
v_i_1220_ = v___x_1247_;
v_bs_1221_ = v___x_1248_;
goto _start;
}
else
{
lean_object* v_a_1250_; lean_object* v___x_1252_; uint8_t v_isShared_1253_; uint8_t v_isSharedCheck_1257_; 
lean_dec_ref(v_bs_x27_1234_);
lean_dec_ref(v_motive_1218_);
lean_dec(v___x_1217_);
lean_dec(v_tail_1215_);
v_a_1250_ = lean_ctor_get(v___x_1244_, 0);
v_isSharedCheck_1257_ = !lean_is_exclusive(v___x_1244_);
if (v_isSharedCheck_1257_ == 0)
{
v___x_1252_ = v___x_1244_;
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
else
{
lean_inc(v_a_1250_);
lean_dec(v___x_1244_);
v___x_1252_ = lean_box(0);
v_isShared_1253_ = v_isSharedCheck_1257_;
goto v_resetjp_1251_;
}
v_resetjp_1251_:
{
lean_object* v___x_1255_; 
if (v_isShared_1253_ == 0)
{
v___x_1255_ = v___x_1252_;
goto v_reusejp_1254_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v_a_1250_);
v___x_1255_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1254_;
}
v_reusejp_1254_:
{
return v___x_1255_;
}
}
}
}
else
{
lean_object* v_a_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1265_; 
lean_dec_ref(v___x_1237_);
lean_dec(v___x_1235_);
lean_dec_ref(v_bs_x27_1234_);
lean_dec(v_v_1232_);
lean_dec_ref(v_motive_1218_);
lean_dec(v___x_1217_);
lean_dec(v_tail_1215_);
v_a_1258_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1265_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1265_ == 0)
{
v___x_1260_ = v___x_1238_;
v_isShared_1261_ = v_isSharedCheck_1265_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_a_1258_);
lean_dec(v___x_1238_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1265_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v___x_1263_; 
if (v_isShared_1261_ == 0)
{
v___x_1263_ = v___x_1260_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_a_1258_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___boxed(lean_object* v_tail_1266_, lean_object* v_params_1267_, lean_object* v___x_1268_, lean_object* v_motive_1269_, lean_object* v_sz_1270_, lean_object* v_i_1271_, lean_object* v_bs_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_){
_start:
{
size_t v_sz_boxed_1278_; size_t v_i_boxed_1279_; lean_object* v_res_1280_; 
v_sz_boxed_1278_ = lean_unbox_usize(v_sz_1270_);
lean_dec(v_sz_1270_);
v_i_boxed_1279_ = lean_unbox_usize(v_i_1271_);
lean_dec(v_i_1271_);
v_res_1280_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_1266_, v_params_1267_, v___x_1268_, v_motive_1269_, v_sz_boxed_1278_, v_i_boxed_1279_, v_bs_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_);
lean_dec(v___y_1276_);
lean_dec_ref(v___y_1275_);
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec_ref(v_params_1267_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2(lean_object* v_ctors_1281_, lean_object* v_indName_1282_, lean_object* v_tail_1283_, lean_object* v_params_1284_, lean_object* v_ism1_1285_, lean_object* v_ism2_1286_, lean_object* v___x_1287_, uint8_t v___x_1288_, uint8_t v___x_1289_, uint8_t v___x_1290_, lean_object* v_name_1291_, lean_object* v___x_1292_, lean_object* v_numParams_1293_, lean_object* v_val_1294_, lean_object* v___x_1295_, lean_object* v___x_1296_, lean_object* v_motive_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___f_1307_; size_t v_sz_1308_; size_t v___x_1309_; lean_object* v___x_1310_; 
v___x_1303_ = lean_array_mk(v_ctors_1281_);
v___x_1304_ = lean_box(v___x_1288_);
v___x_1305_ = lean_box(v___x_1289_);
v___x_1306_ = lean_box(v___x_1290_);
lean_inc(v_numParams_1293_);
lean_inc_ref(v___x_1303_);
lean_inc_ref(v_motive_1297_);
lean_inc_ref(v_params_1284_);
lean_inc(v_tail_1283_);
v___f_1307_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__1___boxed), 23, 17);
lean_closure_set(v___f_1307_, 0, v_indName_1282_);
lean_closure_set(v___f_1307_, 1, v_tail_1283_);
lean_closure_set(v___f_1307_, 2, v_params_1284_);
lean_closure_set(v___f_1307_, 3, v_ism1_1285_);
lean_closure_set(v___f_1307_, 4, v_ism2_1286_);
lean_closure_set(v___f_1307_, 5, v_motive_1297_);
lean_closure_set(v___f_1307_, 6, v___x_1287_);
lean_closure_set(v___f_1307_, 7, v___x_1304_);
lean_closure_set(v___f_1307_, 8, v___x_1305_);
lean_closure_set(v___f_1307_, 9, v___x_1306_);
lean_closure_set(v___f_1307_, 10, v_name_1291_);
lean_closure_set(v___f_1307_, 11, v___x_1292_);
lean_closure_set(v___f_1307_, 12, v___x_1303_);
lean_closure_set(v___f_1307_, 13, v_numParams_1293_);
lean_closure_set(v___f_1307_, 14, v_val_1294_);
lean_closure_set(v___f_1307_, 15, v___x_1295_);
lean_closure_set(v___f_1307_, 16, v___x_1296_);
v_sz_1308_ = lean_array_size(v___x_1303_);
v___x_1309_ = ((size_t)0ULL);
v___x_1310_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_1283_, v_params_1284_, v_numParams_1293_, v_motive_1297_, v_sz_1308_, v___x_1309_, v___x_1303_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_);
lean_dec_ref(v_params_1284_);
if (lean_obj_tag(v___x_1310_) == 0)
{
lean_object* v_a_1311_; uint8_t v___x_1312_; lean_object* v___x_1313_; 
v_a_1311_ = lean_ctor_get(v___x_1310_, 0);
lean_inc(v_a_1311_);
lean_dec_ref_known(v___x_1310_, 1);
v___x_1312_ = 0;
v___x_1313_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7(v_a_1311_, v___f_1307_, v___x_1312_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_);
return v___x_1313_;
}
else
{
lean_object* v_a_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1321_; 
lean_dec_ref(v___f_1307_);
v_a_1314_ = lean_ctor_get(v___x_1310_, 0);
v_isSharedCheck_1321_ = !lean_is_exclusive(v___x_1310_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1316_ = v___x_1310_;
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_a_1314_);
lean_dec(v___x_1310_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1319_; 
if (v_isShared_1317_ == 0)
{
v___x_1319_ = v___x_1316_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_a_1314_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2___boxed(lean_object** _args){
lean_object* v_ctors_1322_ = _args[0];
lean_object* v_indName_1323_ = _args[1];
lean_object* v_tail_1324_ = _args[2];
lean_object* v_params_1325_ = _args[3];
lean_object* v_ism1_1326_ = _args[4];
lean_object* v_ism2_1327_ = _args[5];
lean_object* v___x_1328_ = _args[6];
lean_object* v___x_1329_ = _args[7];
lean_object* v___x_1330_ = _args[8];
lean_object* v___x_1331_ = _args[9];
lean_object* v_name_1332_ = _args[10];
lean_object* v___x_1333_ = _args[11];
lean_object* v_numParams_1334_ = _args[12];
lean_object* v_val_1335_ = _args[13];
lean_object* v___x_1336_ = _args[14];
lean_object* v___x_1337_ = _args[15];
lean_object* v_motive_1338_ = _args[16];
lean_object* v___y_1339_ = _args[17];
lean_object* v___y_1340_ = _args[18];
lean_object* v___y_1341_ = _args[19];
lean_object* v___y_1342_ = _args[20];
lean_object* v___y_1343_ = _args[21];
_start:
{
uint8_t v___x_23529__boxed_1344_; uint8_t v___x_23530__boxed_1345_; uint8_t v___x_23531__boxed_1346_; lean_object* v_res_1347_; 
v___x_23529__boxed_1344_ = lean_unbox(v___x_1329_);
v___x_23530__boxed_1345_ = lean_unbox(v___x_1330_);
v___x_23531__boxed_1346_ = lean_unbox(v___x_1331_);
v_res_1347_ = l_Lean_mkCasesOnSameCtorHet___lam__2(v_ctors_1322_, v_indName_1323_, v_tail_1324_, v_params_1325_, v_ism1_1326_, v_ism2_1327_, v___x_1328_, v___x_23529__boxed_1344_, v___x_23530__boxed_1345_, v___x_23531__boxed_1346_, v_name_1332_, v___x_1333_, v_numParams_1334_, v_val_1335_, v___x_1336_, v___x_1337_, v_motive_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
lean_dec(v___y_1342_);
lean_dec_ref(v___y_1341_);
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3(lean_object* v_ism1_1351_, lean_object* v_head_1352_, lean_object* v_ctors_1353_, lean_object* v_indName_1354_, lean_object* v_tail_1355_, lean_object* v_params_1356_, lean_object* v_name_1357_, lean_object* v___x_1358_, lean_object* v_numParams_1359_, lean_object* v_val_1360_, lean_object* v___x_1361_, lean_object* v___x_1362_, lean_object* v_ism2_1363_, lean_object* v_x_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; uint8_t v___x_1372_; uint8_t v___x_1373_; uint8_t v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___f_1378_; lean_object* v___x_1379_; 
lean_inc_ref(v_ism1_1351_);
v___x_1370_ = l_Array_append___redArg(v_ism1_1351_, v_ism2_1363_);
v___x_1371_ = l_Lean_mkSort(v_head_1352_);
v___x_1372_ = 0;
v___x_1373_ = 1;
v___x_1374_ = 1;
v___x_1375_ = lean_box(v___x_1372_);
v___x_1376_ = lean_box(v___x_1373_);
v___x_1377_ = lean_box(v___x_1374_);
lean_inc_ref(v___x_1370_);
v___f_1378_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__2___boxed), 22, 16);
lean_closure_set(v___f_1378_, 0, v_ctors_1353_);
lean_closure_set(v___f_1378_, 1, v_indName_1354_);
lean_closure_set(v___f_1378_, 2, v_tail_1355_);
lean_closure_set(v___f_1378_, 3, v_params_1356_);
lean_closure_set(v___f_1378_, 4, v_ism1_1351_);
lean_closure_set(v___f_1378_, 5, v_ism2_1363_);
lean_closure_set(v___f_1378_, 6, v___x_1370_);
lean_closure_set(v___f_1378_, 7, v___x_1375_);
lean_closure_set(v___f_1378_, 8, v___x_1376_);
lean_closure_set(v___f_1378_, 9, v___x_1377_);
lean_closure_set(v___f_1378_, 10, v_name_1357_);
lean_closure_set(v___f_1378_, 11, v___x_1358_);
lean_closure_set(v___f_1378_, 12, v_numParams_1359_);
lean_closure_set(v___f_1378_, 13, v_val_1360_);
lean_closure_set(v___f_1378_, 14, v___x_1361_);
lean_closure_set(v___f_1378_, 15, v___x_1362_);
v___x_1379_ = l_Lean_Meta_mkForallFVars(v___x_1370_, v___x_1371_, v___x_1372_, v___x_1373_, v___x_1373_, v___x_1374_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_);
lean_dec_ref(v___x_1370_);
if (lean_obj_tag(v___x_1379_) == 0)
{
lean_object* v_a_1380_; lean_object* v___x_1381_; uint8_t v___x_1382_; lean_object* v___x_1383_; 
v_a_1380_ = lean_ctor_get(v___x_1379_, 0);
lean_inc(v_a_1380_);
lean_dec_ref_known(v___x_1379_, 1);
v___x_1381_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1));
v___x_1382_ = 0;
v___x_1383_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v___x_1381_, v___x_1374_, v_a_1380_, v___f_1378_, v___x_1382_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_);
return v___x_1383_;
}
else
{
lean_dec_ref(v___f_1378_);
return v___x_1379_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___boxed(lean_object** _args){
lean_object* v_ism1_1384_ = _args[0];
lean_object* v_head_1385_ = _args[1];
lean_object* v_ctors_1386_ = _args[2];
lean_object* v_indName_1387_ = _args[3];
lean_object* v_tail_1388_ = _args[4];
lean_object* v_params_1389_ = _args[5];
lean_object* v_name_1390_ = _args[6];
lean_object* v___x_1391_ = _args[7];
lean_object* v_numParams_1392_ = _args[8];
lean_object* v_val_1393_ = _args[9];
lean_object* v___x_1394_ = _args[10];
lean_object* v___x_1395_ = _args[11];
lean_object* v_ism2_1396_ = _args[12];
lean_object* v_x_1397_ = _args[13];
lean_object* v___y_1398_ = _args[14];
lean_object* v___y_1399_ = _args[15];
lean_object* v___y_1400_ = _args[16];
lean_object* v___y_1401_ = _args[17];
lean_object* v___y_1402_ = _args[18];
_start:
{
lean_object* v_res_1403_; 
v_res_1403_ = l_Lean_mkCasesOnSameCtorHet___lam__3(v_ism1_1384_, v_head_1385_, v_ctors_1386_, v_indName_1387_, v_tail_1388_, v_params_1389_, v_name_1390_, v___x_1391_, v_numParams_1392_, v_val_1393_, v___x_1394_, v___x_1395_, v_ism2_1396_, v_x_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_);
lean_dec(v___y_1401_);
lean_dec_ref(v___y_1400_);
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
lean_dec_ref(v_x_1397_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4(lean_object* v_head_1404_, lean_object* v_ctors_1405_, lean_object* v_indName_1406_, lean_object* v_tail_1407_, lean_object* v_params_1408_, lean_object* v_name_1409_, lean_object* v___x_1410_, lean_object* v_numParams_1411_, lean_object* v_val_1412_, lean_object* v___x_1413_, lean_object* v___x_1414_, lean_object* v_t_1415_, lean_object* v___x_1416_, lean_object* v_ism1_1417_, lean_object* v_x_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v___f_1424_; uint8_t v___x_1425_; lean_object* v___x_1426_; 
v___f_1424_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__3___boxed), 19, 12);
lean_closure_set(v___f_1424_, 0, v_ism1_1417_);
lean_closure_set(v___f_1424_, 1, v_head_1404_);
lean_closure_set(v___f_1424_, 2, v_ctors_1405_);
lean_closure_set(v___f_1424_, 3, v_indName_1406_);
lean_closure_set(v___f_1424_, 4, v_tail_1407_);
lean_closure_set(v___f_1424_, 5, v_params_1408_);
lean_closure_set(v___f_1424_, 6, v_name_1409_);
lean_closure_set(v___f_1424_, 7, v___x_1410_);
lean_closure_set(v___f_1424_, 8, v_numParams_1411_);
lean_closure_set(v___f_1424_, 9, v_val_1412_);
lean_closure_set(v___f_1424_, 10, v___x_1413_);
lean_closure_set(v___f_1424_, 11, v___x_1414_);
v___x_1425_ = 0;
v___x_1426_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1415_, v___x_1416_, v___f_1424_, v___x_1425_, v___x_1425_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4___boxed(lean_object** _args){
lean_object* v_head_1427_ = _args[0];
lean_object* v_ctors_1428_ = _args[1];
lean_object* v_indName_1429_ = _args[2];
lean_object* v_tail_1430_ = _args[3];
lean_object* v_params_1431_ = _args[4];
lean_object* v_name_1432_ = _args[5];
lean_object* v___x_1433_ = _args[6];
lean_object* v_numParams_1434_ = _args[7];
lean_object* v_val_1435_ = _args[8];
lean_object* v___x_1436_ = _args[9];
lean_object* v___x_1437_ = _args[10];
lean_object* v_t_1438_ = _args[11];
lean_object* v___x_1439_ = _args[12];
lean_object* v_ism1_1440_ = _args[13];
lean_object* v_x_1441_ = _args[14];
lean_object* v___y_1442_ = _args[15];
lean_object* v___y_1443_ = _args[16];
lean_object* v___y_1444_ = _args[17];
lean_object* v___y_1445_ = _args[18];
lean_object* v___y_1446_ = _args[19];
_start:
{
lean_object* v_res_1447_; 
v_res_1447_ = l_Lean_mkCasesOnSameCtorHet___lam__4(v_head_1427_, v_ctors_1428_, v_indName_1429_, v_tail_1430_, v_params_1431_, v_name_1432_, v___x_1433_, v_numParams_1434_, v_val_1435_, v___x_1436_, v___x_1437_, v_t_1438_, v___x_1439_, v_ism1_1440_, v_x_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_);
lean_dec(v___y_1445_);
lean_dec_ref(v___y_1444_);
lean_dec(v___y_1443_);
lean_dec_ref(v___y_1442_);
lean_dec_ref(v_x_1441_);
return v_res_1447_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5(lean_object* v_numIndices_1448_, lean_object* v___x_1449_, lean_object* v_head_1450_, lean_object* v_ctors_1451_, lean_object* v_indName_1452_, lean_object* v_tail_1453_, lean_object* v_params_1454_, lean_object* v_name_1455_, lean_object* v___x_1456_, lean_object* v_numParams_1457_, lean_object* v_val_1458_, lean_object* v___x_1459_, lean_object* v_x_1460_, lean_object* v_t_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_){
_start:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___f_1469_; uint8_t v___x_1470_; lean_object* v___x_1471_; 
v___x_1467_ = lean_nat_add(v_numIndices_1448_, v___x_1449_);
v___x_1468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_inc_ref(v___x_1468_);
lean_inc_ref(v_t_1461_);
v___f_1469_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__4___boxed), 20, 13);
lean_closure_set(v___f_1469_, 0, v_head_1450_);
lean_closure_set(v___f_1469_, 1, v_ctors_1451_);
lean_closure_set(v___f_1469_, 2, v_indName_1452_);
lean_closure_set(v___f_1469_, 3, v_tail_1453_);
lean_closure_set(v___f_1469_, 4, v_params_1454_);
lean_closure_set(v___f_1469_, 5, v_name_1455_);
lean_closure_set(v___f_1469_, 6, v___x_1456_);
lean_closure_set(v___f_1469_, 7, v_numParams_1457_);
lean_closure_set(v___f_1469_, 8, v_val_1458_);
lean_closure_set(v___f_1469_, 9, v___x_1459_);
lean_closure_set(v___f_1469_, 10, v___x_1449_);
lean_closure_set(v___f_1469_, 11, v_t_1461_);
lean_closure_set(v___f_1469_, 12, v___x_1468_);
v___x_1470_ = 0;
v___x_1471_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1461_, v___x_1468_, v___f_1469_, v___x_1470_, v___x_1470_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_);
return v___x_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5___boxed(lean_object** _args){
lean_object* v_numIndices_1472_ = _args[0];
lean_object* v___x_1473_ = _args[1];
lean_object* v_head_1474_ = _args[2];
lean_object* v_ctors_1475_ = _args[3];
lean_object* v_indName_1476_ = _args[4];
lean_object* v_tail_1477_ = _args[5];
lean_object* v_params_1478_ = _args[6];
lean_object* v_name_1479_ = _args[7];
lean_object* v___x_1480_ = _args[8];
lean_object* v_numParams_1481_ = _args[9];
lean_object* v_val_1482_ = _args[10];
lean_object* v___x_1483_ = _args[11];
lean_object* v_x_1484_ = _args[12];
lean_object* v_t_1485_ = _args[13];
lean_object* v___y_1486_ = _args[14];
lean_object* v___y_1487_ = _args[15];
lean_object* v___y_1488_ = _args[16];
lean_object* v___y_1489_ = _args[17];
lean_object* v___y_1490_ = _args[18];
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_Lean_mkCasesOnSameCtorHet___lam__5(v_numIndices_1472_, v___x_1473_, v_head_1474_, v_ctors_1475_, v_indName_1476_, v_tail_1477_, v_params_1478_, v_name_1479_, v___x_1480_, v_numParams_1481_, v_val_1482_, v___x_1483_, v_x_1484_, v_t_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_);
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
lean_dec_ref(v_x_1484_);
lean_dec(v_numIndices_1472_);
return v_res_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6(lean_object* v_numIndices_1494_, lean_object* v_head_1495_, lean_object* v_ctors_1496_, lean_object* v_indName_1497_, lean_object* v_tail_1498_, lean_object* v_name_1499_, lean_object* v___x_1500_, lean_object* v_numParams_1501_, lean_object* v_val_1502_, lean_object* v___x_1503_, lean_object* v_params_1504_, lean_object* v_t_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v___x_1511_; lean_object* v___f_1512_; lean_object* v___x_1513_; uint8_t v___x_1514_; lean_object* v___x_1515_; 
v___x_1511_ = lean_unsigned_to_nat(1u);
v___f_1512_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__5___boxed), 19, 12);
lean_closure_set(v___f_1512_, 0, v_numIndices_1494_);
lean_closure_set(v___f_1512_, 1, v___x_1511_);
lean_closure_set(v___f_1512_, 2, v_head_1495_);
lean_closure_set(v___f_1512_, 3, v_ctors_1496_);
lean_closure_set(v___f_1512_, 4, v_indName_1497_);
lean_closure_set(v___f_1512_, 5, v_tail_1498_);
lean_closure_set(v___f_1512_, 6, v_params_1504_);
lean_closure_set(v___f_1512_, 7, v_name_1499_);
lean_closure_set(v___f_1512_, 8, v___x_1500_);
lean_closure_set(v___f_1512_, 9, v_numParams_1501_);
lean_closure_set(v___f_1512_, 10, v_val_1502_);
lean_closure_set(v___f_1512_, 11, v___x_1503_);
v___x_1513_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0));
v___x_1514_ = 0;
v___x_1515_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_1505_, v___x_1513_, v___f_1512_, v___x_1514_, v___x_1514_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
return v___x_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6___boxed(lean_object** _args){
lean_object* v_numIndices_1516_ = _args[0];
lean_object* v_head_1517_ = _args[1];
lean_object* v_ctors_1518_ = _args[2];
lean_object* v_indName_1519_ = _args[3];
lean_object* v_tail_1520_ = _args[4];
lean_object* v_name_1521_ = _args[5];
lean_object* v___x_1522_ = _args[6];
lean_object* v_numParams_1523_ = _args[7];
lean_object* v_val_1524_ = _args[8];
lean_object* v___x_1525_ = _args[9];
lean_object* v_params_1526_ = _args[10];
lean_object* v_t_1527_ = _args[11];
lean_object* v___y_1528_ = _args[12];
lean_object* v___y_1529_ = _args[13];
lean_object* v___y_1530_ = _args[14];
lean_object* v___y_1531_ = _args[15];
lean_object* v___y_1532_ = _args[16];
_start:
{
lean_object* v_res_1533_; 
v_res_1533_ = l_Lean_mkCasesOnSameCtorHet___lam__6(v_numIndices_1516_, v_head_1517_, v_ctors_1518_, v_indName_1519_, v_tail_1520_, v_name_1521_, v___x_1522_, v_numParams_1523_, v_val_1524_, v___x_1525_, v_params_1526_, v_t_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
lean_dec(v___y_1529_);
lean_dec_ref(v___y_1528_);
return v_res_1533_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7(lean_object* v_a_1534_, lean_object* v_declName_1535_, lean_object* v_levelParams_1536_, uint8_t v___x_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v___x_1543_; 
lean_inc_ref(v_a_1534_);
v___x_1543_ = lean_infer_type(v_a_1534_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
if (lean_obj_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v_a_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1555_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_a_1544_);
lean_dec_ref_known(v___x_1543_, 1);
v___x_1545_ = lean_box(1);
v___x_1546_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_declName_1535_, v_levelParams_1536_, v_a_1544_, v_a_1534_, v___x_1545_, v___y_1541_);
v_a_1547_ = lean_ctor_get(v___x_1546_, 0);
v_isSharedCheck_1555_ = !lean_is_exclusive(v___x_1546_);
if (v_isSharedCheck_1555_ == 0)
{
v___x_1549_ = v___x_1546_;
v_isShared_1550_ = v_isSharedCheck_1555_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_a_1547_);
lean_dec(v___x_1546_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1555_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v___x_1552_; 
if (v_isShared_1550_ == 0)
{
lean_ctor_set_tag(v___x_1549_, 1);
v___x_1552_ = v___x_1549_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v_a_1547_);
v___x_1552_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
lean_object* v___x_1553_; 
v___x_1553_ = l_Lean_addDecl(v___x_1552_, v___x_1537_, v___y_1540_, v___y_1541_);
return v___x_1553_;
}
}
}
else
{
lean_object* v_a_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1563_; 
lean_dec(v_levelParams_1536_);
lean_dec(v_declName_1535_);
lean_dec_ref(v_a_1534_);
v_a_1556_ = lean_ctor_get(v___x_1543_, 0);
v_isSharedCheck_1563_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1558_ = v___x_1543_;
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_a_1556_);
lean_dec(v___x_1543_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1563_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v___x_1561_; 
if (v_isShared_1559_ == 0)
{
v___x_1561_ = v___x_1558_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_a_1556_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7___boxed(lean_object* v_a_1564_, lean_object* v_declName_1565_, lean_object* v_levelParams_1566_, lean_object* v___x_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_){
_start:
{
uint8_t v___x_23817__boxed_1573_; lean_object* v_res_1574_; 
v___x_23817__boxed_1573_ = lean_unbox(v___x_1567_);
v_res_1574_ = l_Lean_mkCasesOnSameCtorHet___lam__7(v_a_1564_, v_declName_1565_, v_levelParams_1566_, v___x_23817__boxed_1573_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_);
lean_dec(v___y_1571_);
lean_dec_ref(v___y_1570_);
lean_dec(v___y_1569_);
lean_dec_ref(v___y_1568_);
return v_res_1574_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(lean_object* v_a_1575_, lean_object* v_a_1576_){
_start:
{
if (lean_obj_tag(v_a_1575_) == 0)
{
lean_object* v___x_1577_; 
v___x_1577_ = l_List_reverse___redArg(v_a_1576_);
return v___x_1577_;
}
else
{
lean_object* v_head_1578_; lean_object* v_tail_1579_; lean_object* v___x_1581_; uint8_t v_isShared_1582_; uint8_t v_isSharedCheck_1588_; 
v_head_1578_ = lean_ctor_get(v_a_1575_, 0);
v_tail_1579_ = lean_ctor_get(v_a_1575_, 1);
v_isSharedCheck_1588_ = !lean_is_exclusive(v_a_1575_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1581_ = v_a_1575_;
v_isShared_1582_ = v_isSharedCheck_1588_;
goto v_resetjp_1580_;
}
else
{
lean_inc(v_tail_1579_);
lean_inc(v_head_1578_);
lean_dec(v_a_1575_);
v___x_1581_ = lean_box(0);
v_isShared_1582_ = v_isSharedCheck_1588_;
goto v_resetjp_1580_;
}
v_resetjp_1580_:
{
lean_object* v___x_1583_; lean_object* v___x_1585_; 
v___x_1583_ = l_Lean_mkLevelParam(v_head_1578_);
if (v_isShared_1582_ == 0)
{
lean_ctor_set(v___x_1581_, 1, v_a_1576_);
lean_ctor_set(v___x_1581_, 0, v___x_1583_);
v___x_1585_ = v___x_1581_;
goto v_reusejp_1584_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v___x_1583_);
lean_ctor_set(v_reuseFailAlloc_1587_, 1, v_a_1576_);
v___x_1585_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1584_;
}
v_reusejp_1584_:
{
v_a_1575_ = v_tail_1579_;
v_a_1576_ = v___x_1585_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(lean_object* v_msgData_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_){
_start:
{
lean_object* v___x_1595_; lean_object* v_env_1596_; uint8_t v___x_1597_; lean_object* v_env_1598_; lean_object* v___x_1599_; lean_object* v_toCold_1600_; lean_object* v_mctx_1601_; lean_object* v_lctx_1602_; lean_object* v_options_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1595_ = lean_st_ref_get(v___y_1593_);
v_env_1596_ = lean_ctor_get(v___x_1595_, 0);
lean_inc_ref(v_env_1596_);
lean_dec(v___x_1595_);
v___x_1597_ = 0;
v_env_1598_ = l_Lean_Environment_setRecordingDeps(v_env_1596_, v___x_1597_);
v___x_1599_ = lean_st_ref_get(v___y_1591_);
v_toCold_1600_ = lean_ctor_get(v___y_1592_, 0);
v_mctx_1601_ = lean_ctor_get(v___x_1599_, 0);
lean_inc_ref(v_mctx_1601_);
lean_dec(v___x_1599_);
v_lctx_1602_ = lean_ctor_get(v___y_1590_, 2);
v_options_1603_ = lean_ctor_get(v_toCold_1600_, 2);
lean_inc_ref(v_options_1603_);
lean_inc_ref(v_lctx_1602_);
v___x_1604_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1604_, 0, v_env_1598_);
lean_ctor_set(v___x_1604_, 1, v_mctx_1601_);
lean_ctor_set(v___x_1604_, 2, v_lctx_1602_);
lean_ctor_set(v___x_1604_, 3, v_options_1603_);
v___x_1605_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1604_);
lean_ctor_set(v___x_1605_, 1, v_msgData_1589_);
v___x_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27___boxed(lean_object* v_msgData_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
lean_object* v_res_1613_; 
v_res_1613_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(v_msgData_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(lean_object* v_msg_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v_ref_1620_; lean_object* v___x_1621_; lean_object* v_a_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1630_; 
v_ref_1620_ = lean_ctor_get(v___y_1617_, 2);
v___x_1621_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23_spec__27(v_msg_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
v_a_1622_ = lean_ctor_get(v___x_1621_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1621_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1624_ = v___x_1621_;
v_isShared_1625_ = v_isSharedCheck_1630_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_a_1622_);
lean_dec(v___x_1621_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1630_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v___x_1626_; lean_object* v___x_1628_; 
lean_inc(v_ref_1620_);
v___x_1626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1626_, 0, v_ref_1620_);
lean_ctor_set(v___x_1626_, 1, v_a_1622_);
if (v_isShared_1625_ == 0)
{
lean_ctor_set_tag(v___x_1624_, 1);
lean_ctor_set(v___x_1624_, 0, v___x_1626_);
v___x_1628_ = v___x_1624_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1626_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
return v___x_1628_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg___boxed(lean_object* v_msg_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_){
_start:
{
lean_object* v_res_1637_; 
v_res_1637_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_);
lean_dec(v___y_1635_);
lean_dec_ref(v___y_1634_);
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1632_);
return v_res_1637_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(lean_object* v_ref_1638_, lean_object* v_msg_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v_toCold_1645_; lean_object* v_currRecDepth_1646_; lean_object* v_ref_1647_; uint16_t v_optionFlags_1648_; uint8_t v_suppressElabErrors_1649_; uint8_t v_checkDeprecated_1650_; uint8_t v_isRecordingDeps_1651_; lean_object* v_ref_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; 
v_toCold_1645_ = lean_ctor_get(v___y_1642_, 0);
v_currRecDepth_1646_ = lean_ctor_get(v___y_1642_, 1);
v_ref_1647_ = lean_ctor_get(v___y_1642_, 2);
v_optionFlags_1648_ = lean_ctor_get_uint16(v___y_1642_, sizeof(void*)*3);
v_suppressElabErrors_1649_ = lean_ctor_get_uint8(v___y_1642_, sizeof(void*)*3 + 2);
v_checkDeprecated_1650_ = lean_ctor_get_uint8(v___y_1642_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1651_ = lean_ctor_get_uint8(v___y_1642_, sizeof(void*)*3 + 4);
v_ref_1652_ = l_Lean_replaceRef(v_ref_1638_, v_ref_1647_);
lean_inc(v_currRecDepth_1646_);
lean_inc_ref(v_toCold_1645_);
v___x_1653_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1653_, 0, v_toCold_1645_);
lean_ctor_set(v___x_1653_, 1, v_currRecDepth_1646_);
lean_ctor_set(v___x_1653_, 2, v_ref_1652_);
lean_ctor_set_uint16(v___x_1653_, sizeof(void*)*3, v_optionFlags_1648_);
lean_ctor_set_uint8(v___x_1653_, sizeof(void*)*3 + 2, v_suppressElabErrors_1649_);
lean_ctor_set_uint8(v___x_1653_, sizeof(void*)*3 + 3, v_checkDeprecated_1650_);
lean_ctor_set_uint8(v___x_1653_, sizeof(void*)*3 + 4, v_isRecordingDeps_1651_);
v___x_1654_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_1639_, v___y_1640_, v___y_1641_, v___x_1653_, v___y_1643_);
lean_dec_ref_known(v___x_1653_, 3);
return v___x_1654_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg___boxed(lean_object* v_ref_1655_, lean_object* v_msg_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_res_1662_; 
v_res_1662_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_1655_, v_msg_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_);
lean_dec(v___y_1660_);
lean_dec_ref(v___y_1659_);
lean_dec(v___y_1658_);
lean_dec_ref(v___y_1657_);
lean_dec(v_ref_1655_);
return v_res_1662_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0(void){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1663_);
return v___x_1664_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1(void){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1665_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0);
v___x_1666_ = lean_unsigned_to_nat(0u);
v___x_1667_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1666_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
lean_ctor_set(v___x_1667_, 2, v___x_1666_);
lean_ctor_set(v___x_1667_, 3, v___x_1666_);
lean_ctor_set(v___x_1667_, 4, v___x_1665_);
lean_ctor_set(v___x_1667_, 5, v___x_1665_);
lean_ctor_set(v___x_1667_, 6, v___x_1665_);
lean_ctor_set(v___x_1667_, 7, v___x_1665_);
lean_ctor_set(v___x_1667_, 8, v___x_1665_);
lean_ctor_set(v___x_1667_, 9, v___x_1665_);
lean_ctor_set(v___x_1667_, 10, v___x_1665_);
return v___x_1667_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2(void){
_start:
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1668_ = lean_unsigned_to_nat(32u);
v___x_1669_ = lean_mk_empty_array_with_capacity(v___x_1668_);
v___x_1670_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1669_);
return v___x_1670_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3(void){
_start:
{
size_t v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1671_ = ((size_t)5ULL);
v___x_1672_ = lean_unsigned_to_nat(0u);
v___x_1673_ = lean_unsigned_to_nat(32u);
v___x_1674_ = lean_mk_empty_array_with_capacity(v___x_1673_);
v___x_1675_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__2);
v___x_1676_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1676_, 0, v___x_1675_);
lean_ctor_set(v___x_1676_, 1, v___x_1674_);
lean_ctor_set(v___x_1676_, 2, v___x_1672_);
lean_ctor_set(v___x_1676_, 3, v___x_1672_);
lean_ctor_set_usize(v___x_1676_, 4, v___x_1671_);
return v___x_1676_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4(void){
_start:
{
lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1677_ = lean_box(1);
v___x_1678_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__3);
v___x_1679_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__0);
v___x_1680_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1680_, 0, v___x_1679_);
lean_ctor_set(v___x_1680_, 1, v___x_1678_);
lean_ctor_set(v___x_1680_, 2, v___x_1677_);
return v___x_1680_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6(void){
_start:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1682_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__5));
v___x_1683_ = l_Lean_stringToMessageData(v___x_1682_);
return v___x_1683_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8(void){
_start:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1685_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__7));
v___x_1686_ = l_Lean_stringToMessageData(v___x_1685_);
return v___x_1686_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10(void){
_start:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1688_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__9));
v___x_1689_ = l_Lean_stringToMessageData(v___x_1688_);
return v___x_1689_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12(void){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1691_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__11));
v___x_1692_ = l_Lean_stringToMessageData(v___x_1691_);
return v___x_1692_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14(void){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__13));
v___x_1695_ = l_Lean_stringToMessageData(v___x_1694_);
return v___x_1695_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16(void){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1697_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__15));
v___x_1698_ = l_Lean_stringToMessageData(v___x_1697_);
return v___x_1698_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18(void){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__17));
v___x_1701_ = l_Lean_stringToMessageData(v___x_1700_);
return v___x_1701_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20(void){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1703_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__19));
v___x_1704_ = l_Lean_stringToMessageData(v___x_1703_);
return v___x_1704_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22(void){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1706_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__21));
v___x_1707_ = l_Lean_stringToMessageData(v___x_1706_);
return v___x_1707_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24(void){
_start:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; 
v___x_1709_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__23));
v___x_1710_ = l_Lean_stringToMessageData(v___x_1709_);
return v___x_1710_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26(void){
_start:
{
lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1712_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__25));
v___x_1713_ = l_Lean_stringToMessageData(v___x_1712_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(lean_object* v_msg_1714_, lean_object* v_declHint_1715_, lean_object* v___y_1716_){
_start:
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v_env_1720_; uint8_t v___x_1721_; 
v___x_1718_ = lean_box(0);
v___x_1719_ = lean_st_ref_get(v___y_1716_);
v_env_1720_ = lean_ctor_get(v___x_1719_, 0);
lean_inc_ref(v_env_1720_);
lean_dec(v___x_1719_);
v___x_1721_ = l_Lean_Name_isAnonymous(v_declHint_1715_);
if (v___x_1721_ == 0)
{
uint8_t v_isExporting_1722_; 
v_isExporting_1722_ = lean_ctor_get_uint8(v_env_1720_, sizeof(void*)*13);
if (v_isExporting_1722_ == 0)
{
lean_object* v___x_1723_; 
lean_dec_ref(v_env_1720_);
lean_dec(v_declHint_1715_);
v___x_1723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1723_, 0, v_msg_1714_);
return v___x_1723_;
}
else
{
lean_object* v___x_1724_; uint8_t v___x_1725_; 
lean_inc_ref(v_env_1720_);
v___x_1724_ = l_Lean_Environment_setExporting(v_env_1720_, v___x_1721_);
lean_inc(v_declHint_1715_);
lean_inc_ref(v___x_1724_);
v___x_1725_ = l_Lean_Environment_contains(v___x_1724_, v_declHint_1715_, v_isExporting_1722_);
if (v___x_1725_ == 0)
{
lean_object* v___x_1726_; 
lean_dec_ref(v___x_1724_);
lean_dec_ref(v_env_1720_);
lean_dec(v_declHint_1715_);
v___x_1726_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1726_, 0, v_msg_1714_);
return v___x_1726_;
}
else
{
lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v_c_1732_; lean_object* v___x_1733_; 
v___x_1727_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__1);
v___x_1728_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__4);
v___x_1729_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1724_);
v___x_1730_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1724_);
lean_ctor_set(v___x_1730_, 1, v___x_1727_);
lean_ctor_set(v___x_1730_, 2, v___x_1728_);
lean_ctor_set(v___x_1730_, 3, v___x_1729_);
lean_inc(v_declHint_1715_);
v___x_1731_ = l_Lean_MessageData_ofConstName(v_declHint_1715_, v___x_1721_);
v_c_1732_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_1732_, 0, v___x_1730_);
lean_ctor_set(v_c_1732_, 1, v___x_1731_);
v___x_1733_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1724_, v_declHint_1715_);
lean_dec_ref(v___x_1724_);
if (lean_obj_tag(v___x_1733_) == 0)
{
lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
lean_dec_ref(v_env_1720_);
lean_dec(v_declHint_1715_);
v___x_1734_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6);
v___x_1735_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1734_);
lean_ctor_set(v___x_1735_, 1, v_c_1732_);
v___x_1736_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__8);
v___x_1737_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1737_, 0, v___x_1735_);
lean_ctor_set(v___x_1737_, 1, v___x_1736_);
v___x_1738_ = l_Lean_MessageData_note(v___x_1737_);
v___x_1739_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1739_, 0, v_msg_1714_);
lean_ctor_set(v___x_1739_, 1, v___x_1738_);
v___x_1740_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
return v___x_1740_;
}
else
{
lean_object* v_val_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1794_; 
v_val_1741_ = lean_ctor_get(v___x_1733_, 0);
v_isSharedCheck_1794_ = !lean_is_exclusive(v___x_1733_);
if (v_isSharedCheck_1794_ == 0)
{
v___x_1743_ = v___x_1733_;
v_isShared_1744_ = v_isSharedCheck_1794_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_val_1741_);
lean_dec(v___x_1733_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1794_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
lean_object* v___x_1745_; lean_object* v_modules_1746_; lean_object* v_moduleNames_1747_; lean_object* v_mod_1748_; uint8_t v___x_1763_; 
v___x_1745_ = l_Lean_Environment_header(v_env_1720_);
lean_dec_ref(v_env_1720_);
v_modules_1746_ = lean_ctor_get(v___x_1745_, 3);
lean_inc_ref(v_modules_1746_);
v_moduleNames_1747_ = lean_ctor_get(v___x_1745_, 4);
lean_inc_ref(v_moduleNames_1747_);
lean_dec_ref(v___x_1745_);
v_mod_1748_ = lean_array_get(v___x_1718_, v_moduleNames_1747_, v_val_1741_);
lean_dec_ref(v_moduleNames_1747_);
v___x_1763_ = l_Lean_isPrivateName(v_declHint_1715_);
lean_dec(v_declHint_1715_);
if (v___x_1763_ == 0)
{
lean_object* v___x_1764_; uint8_t v___x_1765_; 
v___x_1764_ = lean_array_get_size(v_modules_1746_);
v___x_1765_ = lean_nat_dec_lt(v_val_1741_, v___x_1764_);
if (v___x_1765_ == 0)
{
lean_dec_ref(v_modules_1746_);
lean_dec(v_val_1741_);
goto v___jp_1749_;
}
else
{
lean_object* v___x_1766_; lean_object* v_toImport_1767_; uint8_t v_isExported_1768_; 
v___x_1766_ = lean_array_fget(v_modules_1746_, v_val_1741_);
lean_dec(v_val_1741_);
lean_dec_ref(v_modules_1746_);
v_toImport_1767_ = lean_ctor_get(v___x_1766_, 0);
lean_inc_ref(v_toImport_1767_);
lean_dec(v___x_1766_);
v_isExported_1768_ = lean_ctor_get_uint8(v_toImport_1767_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1767_);
if (v_isExported_1768_ == 0)
{
goto v___jp_1749_;
}
else
{
lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
lean_del_object(v___x_1743_);
v___x_1769_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__16);
v___x_1770_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1769_);
lean_ctor_set(v___x_1770_, 1, v_c_1732_);
v___x_1771_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__18);
v___x_1772_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1770_);
lean_ctor_set(v___x_1772_, 1, v___x_1771_);
v___x_1773_ = l_Lean_MessageData_ofName(v_mod_1748_);
lean_inc_ref(v___x_1773_);
v___x_1774_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1772_);
lean_ctor_set(v___x_1774_, 1, v___x_1773_);
v___x_1775_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__20);
v___x_1776_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1776_, 0, v___x_1774_);
lean_ctor_set(v___x_1776_, 1, v___x_1775_);
v___x_1777_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1776_);
lean_ctor_set(v___x_1777_, 1, v___x_1773_);
v___x_1778_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__22);
v___x_1779_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1779_, 0, v___x_1777_);
lean_ctor_set(v___x_1779_, 1, v___x_1778_);
v___x_1780_ = l_Lean_MessageData_note(v___x_1779_);
v___x_1781_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1781_, 0, v_msg_1714_);
lean_ctor_set(v___x_1781_, 1, v___x_1780_);
v___x_1782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1781_);
return v___x_1782_;
}
}
}
else
{
lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
lean_dec_ref(v_modules_1746_);
lean_del_object(v___x_1743_);
lean_dec(v_val_1741_);
v___x_1783_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__6);
v___x_1784_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1783_);
lean_ctor_set(v___x_1784_, 1, v_c_1732_);
v___x_1785_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__24);
v___x_1786_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1784_);
lean_ctor_set(v___x_1786_, 1, v___x_1785_);
v___x_1787_ = l_Lean_MessageData_ofName(v_mod_1748_);
v___x_1788_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1786_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
v___x_1789_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__26);
v___x_1790_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1788_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
v___x_1791_ = l_Lean_MessageData_note(v___x_1790_);
v___x_1792_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1792_, 0, v_msg_1714_);
lean_ctor_set(v___x_1792_, 1, v___x_1791_);
v___x_1793_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1792_);
return v___x_1793_;
}
v___jp_1749_:
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1761_; 
v___x_1750_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__10);
v___x_1751_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1750_);
lean_ctor_set(v___x_1751_, 1, v_c_1732_);
v___x_1752_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__12);
v___x_1753_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1753_, 0, v___x_1751_);
lean_ctor_set(v___x_1753_, 1, v___x_1752_);
v___x_1754_ = l_Lean_MessageData_ofName(v_mod_1748_);
v___x_1755_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1755_, 0, v___x_1753_);
lean_ctor_set(v___x_1755_, 1, v___x_1754_);
v___x_1756_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___closed__14);
v___x_1757_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1757_, 0, v___x_1755_);
lean_ctor_set(v___x_1757_, 1, v___x_1756_);
v___x_1758_ = l_Lean_MessageData_note(v___x_1757_);
v___x_1759_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1759_, 0, v_msg_1714_);
lean_ctor_set(v___x_1759_, 1, v___x_1758_);
if (v_isShared_1744_ == 0)
{
lean_ctor_set_tag(v___x_1743_, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1759_);
v___x_1761_ = v___x_1743_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v___x_1759_);
v___x_1761_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
return v___x_1761_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1795_; 
lean_dec_ref(v_env_1720_);
lean_dec(v_declHint_1715_);
v___x_1795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1795_, 0, v_msg_1714_);
return v___x_1795_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg___boxed(lean_object* v_msg_1796_, lean_object* v_declHint_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_1796_, v_declHint_1797_, v___y_1798_);
lean_dec(v___y_1798_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(lean_object* v_msg_1801_, lean_object* v_declHint_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v___x_1808_; lean_object* v_a_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1818_; 
v___x_1808_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_1801_, v_declHint_1802_, v___y_1806_);
v_a_1809_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1818_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1811_ = v___x_1808_;
v_isShared_1812_ = v_isSharedCheck_1818_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_a_1809_);
lean_dec(v___x_1808_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1818_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1816_; 
v___x_1813_ = l_Lean_unknownIdentifierMessageTag;
v___x_1814_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1813_);
lean_ctor_set(v___x_1814_, 1, v_a_1809_);
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 0, v___x_1814_);
v___x_1816_ = v___x_1811_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v___x_1814_);
v___x_1816_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
return v___x_1816_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25___boxed(lean_object* v_msg_1819_, lean_object* v_declHint_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_){
_start:
{
lean_object* v_res_1826_; 
v_res_1826_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(v_msg_1819_, v_declHint_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
lean_dec(v___y_1824_);
lean_dec_ref(v___y_1823_);
lean_dec(v___y_1822_);
lean_dec_ref(v___y_1821_);
return v_res_1826_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(lean_object* v_ref_1827_, lean_object* v_msg_1828_, lean_object* v_declHint_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
lean_object* v___x_1835_; lean_object* v_a_1836_; lean_object* v___x_1837_; 
v___x_1835_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25(v_msg_1828_, v_declHint_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v_a_1836_ = lean_ctor_get(v___x_1835_, 0);
lean_inc(v_a_1836_);
lean_dec_ref(v___x_1835_);
v___x_1837_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_1827_, v_a_1836_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg___boxed(lean_object* v_ref_1838_, lean_object* v_msg_1839_, lean_object* v_declHint_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_){
_start:
{
lean_object* v_res_1846_; 
v_res_1846_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_1838_, v_msg_1839_, v_declHint_1840_, v___y_1841_, v___y_1842_, v___y_1843_, v___y_1844_);
lean_dec(v___y_1844_);
lean_dec_ref(v___y_1843_);
lean_dec(v___y_1842_);
lean_dec_ref(v___y_1841_);
lean_dec(v_ref_1838_);
return v_res_1846_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
v___x_1848_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__0));
v___x_1849_ = l_Lean_stringToMessageData(v___x_1848_);
return v___x_1849_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1851_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__2));
v___x_1852_ = l_Lean_stringToMessageData(v___x_1851_);
return v___x_1852_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(lean_object* v_ref_1853_, lean_object* v_constName_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_){
_start:
{
lean_object* v___x_1860_; uint8_t v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; 
v___x_1860_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__1);
v___x_1861_ = 0;
lean_inc(v_constName_1854_);
v___x_1862_ = l_Lean_MessageData_ofConstName(v_constName_1854_, v___x_1861_);
v___x_1863_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1860_);
lean_ctor_set(v___x_1863_, 1, v___x_1862_);
v___x_1864_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3);
v___x_1865_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1863_);
lean_ctor_set(v___x_1865_, 1, v___x_1864_);
v___x_1866_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_1853_, v___x_1865_, v_constName_1854_, v___y_1855_, v___y_1856_, v___y_1857_, v___y_1858_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___boxed(lean_object* v_ref_1867_, lean_object* v_constName_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_1867_, v_constName_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_);
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v_ref_1867_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(lean_object* v_constName_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v_ref_1881_; lean_object* v___x_1882_; 
v_ref_1881_ = lean_ctor_get(v___y_1878_, 2);
v___x_1882_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_1881_, v_constName_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
return v___x_1882_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
lean_object* v_res_1889_; 
v_res_1889_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
return v_res_1889_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(lean_object* v_constName_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_){
_start:
{
lean_object* v___x_1896_; lean_object* v_env_1897_; uint8_t v___x_1898_; lean_object* v___x_1899_; 
v___x_1896_ = lean_st_ref_get(v___y_1894_);
v_env_1897_ = lean_ctor_get(v___x_1896_, 0);
lean_inc_ref(v_env_1897_);
lean_dec(v___x_1896_);
v___x_1898_ = 0;
lean_inc(v_constName_1890_);
v___x_1899_ = l_Lean_Environment_findConstVal_x3f(v_env_1897_, v_constName_1890_, v___x_1898_);
if (lean_obj_tag(v___x_1899_) == 0)
{
lean_object* v___x_1900_; 
v___x_1900_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1890_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_);
return v___x_1900_;
}
else
{
lean_object* v_val_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1908_; 
lean_dec(v_constName_1890_);
v_val_1901_ = lean_ctor_get(v___x_1899_, 0);
v_isSharedCheck_1908_ = !lean_is_exclusive(v___x_1899_);
if (v_isSharedCheck_1908_ == 0)
{
v___x_1903_ = v___x_1899_;
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_val_1901_);
lean_dec(v___x_1899_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1908_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1906_; 
if (v_isShared_1904_ == 0)
{
lean_ctor_set_tag(v___x_1903_, 0);
v___x_1906_ = v___x_1903_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v_val_1901_);
v___x_1906_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
return v___x_1906_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1___boxed(lean_object* v_constName_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_){
_start:
{
lean_object* v_res_1915_; 
v_res_1915_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v_constName_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
lean_dec(v___y_1913_);
lean_dec_ref(v___y_1912_);
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
return v_res_1915_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0(void){
_start:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1916_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1917_, 0, v___x_1916_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg(){
_start:
{
lean_object* v___x_1919_; 
v___x_1919_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___closed__0);
return v___x_1919_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg___boxed(lean_object* v___dummy_1920_){
_start:
{
lean_object* v_res_1921_; 
v_res_1921_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg();
return v_res_1921_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(lean_object* v___y_1922_, uint8_t v_isExporting_1923_, lean_object* v___x_1924_, lean_object* v___y_1925_, lean_object* v___x_1926_, lean_object* v_a_x3f_1927_){
_start:
{
lean_object* v___x_1929_; lean_object* v_env_1930_; lean_object* v_nextMacroScope_1931_; lean_object* v_ngen_1932_; lean_object* v_auxDeclNGen_1933_; lean_object* v_traceState_1934_; lean_object* v_recordedDeps_1935_; lean_object* v_messages_1936_; lean_object* v_infoState_1937_; lean_object* v_snapshotTasks_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_1963_; 
v___x_1929_ = lean_st_ref_take(v___y_1922_);
v_env_1930_ = lean_ctor_get(v___x_1929_, 0);
v_nextMacroScope_1931_ = lean_ctor_get(v___x_1929_, 1);
v_ngen_1932_ = lean_ctor_get(v___x_1929_, 2);
v_auxDeclNGen_1933_ = lean_ctor_get(v___x_1929_, 3);
v_traceState_1934_ = lean_ctor_get(v___x_1929_, 4);
v_recordedDeps_1935_ = lean_ctor_get(v___x_1929_, 6);
v_messages_1936_ = lean_ctor_get(v___x_1929_, 7);
v_infoState_1937_ = lean_ctor_get(v___x_1929_, 8);
v_snapshotTasks_1938_ = lean_ctor_get(v___x_1929_, 9);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1929_);
if (v_isSharedCheck_1963_ == 0)
{
lean_object* v_unused_1964_; 
v_unused_1964_ = lean_ctor_get(v___x_1929_, 5);
lean_dec(v_unused_1964_);
v___x_1940_ = v___x_1929_;
v_isShared_1941_ = v_isSharedCheck_1963_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_snapshotTasks_1938_);
lean_inc(v_infoState_1937_);
lean_inc(v_messages_1936_);
lean_inc(v_recordedDeps_1935_);
lean_inc(v_traceState_1934_);
lean_inc(v_auxDeclNGen_1933_);
lean_inc(v_ngen_1932_);
lean_inc(v_nextMacroScope_1931_);
lean_inc(v_env_1930_);
lean_dec(v___x_1929_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_1963_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
lean_object* v___x_1942_; lean_object* v___x_1944_; 
v___x_1942_ = l_Lean_Environment_setExporting(v_env_1930_, v_isExporting_1923_);
if (v_isShared_1941_ == 0)
{
lean_ctor_set(v___x_1940_, 5, v___x_1924_);
lean_ctor_set(v___x_1940_, 0, v___x_1942_);
v___x_1944_ = v___x_1940_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v___x_1942_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v_nextMacroScope_1931_);
lean_ctor_set(v_reuseFailAlloc_1962_, 2, v_ngen_1932_);
lean_ctor_set(v_reuseFailAlloc_1962_, 3, v_auxDeclNGen_1933_);
lean_ctor_set(v_reuseFailAlloc_1962_, 4, v_traceState_1934_);
lean_ctor_set(v_reuseFailAlloc_1962_, 5, v___x_1924_);
lean_ctor_set(v_reuseFailAlloc_1962_, 6, v_recordedDeps_1935_);
lean_ctor_set(v_reuseFailAlloc_1962_, 7, v_messages_1936_);
lean_ctor_set(v_reuseFailAlloc_1962_, 8, v_infoState_1937_);
lean_ctor_set(v_reuseFailAlloc_1962_, 9, v_snapshotTasks_1938_);
v___x_1944_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v_mctx_1947_; lean_object* v_zetaDeltaFVarIds_1948_; lean_object* v_postponed_1949_; lean_object* v_diag_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1960_; 
v___x_1945_ = lean_st_ref_put(v___y_1922_, v___x_1944_);
v___x_1946_ = lean_st_ref_take(v___y_1925_);
v_mctx_1947_ = lean_ctor_get(v___x_1946_, 0);
v_zetaDeltaFVarIds_1948_ = lean_ctor_get(v___x_1946_, 2);
v_postponed_1949_ = lean_ctor_get(v___x_1946_, 3);
v_diag_1950_ = lean_ctor_get(v___x_1946_, 4);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1946_);
if (v_isSharedCheck_1960_ == 0)
{
lean_object* v_unused_1961_; 
v_unused_1961_ = lean_ctor_get(v___x_1946_, 1);
lean_dec(v_unused_1961_);
v___x_1952_ = v___x_1946_;
v_isShared_1953_ = v_isSharedCheck_1960_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_diag_1950_);
lean_inc(v_postponed_1949_);
lean_inc(v_zetaDeltaFVarIds_1948_);
lean_inc(v_mctx_1947_);
lean_dec(v___x_1946_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1960_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v___x_1954_; lean_object* v___x_1956_; 
v___x_1954_ = lean_box(0);
if (v_isShared_1953_ == 0)
{
lean_ctor_set(v___x_1952_, 1, v___x_1926_);
v___x_1956_ = v___x_1952_;
goto v_reusejp_1955_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_mctx_1947_);
lean_ctor_set(v_reuseFailAlloc_1959_, 1, v___x_1926_);
lean_ctor_set(v_reuseFailAlloc_1959_, 2, v_zetaDeltaFVarIds_1948_);
lean_ctor_set(v_reuseFailAlloc_1959_, 3, v_postponed_1949_);
lean_ctor_set(v_reuseFailAlloc_1959_, 4, v_diag_1950_);
v___x_1956_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1955_;
}
v_reusejp_1955_:
{
lean_object* v___x_1957_; lean_object* v___x_1958_; 
v___x_1957_ = lean_st_ref_put(v___y_1925_, v___x_1956_);
v___x_1958_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1954_);
return v___x_1958_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0___boxed(lean_object* v___y_1965_, lean_object* v_isExporting_1966_, lean_object* v___x_1967_, lean_object* v___y_1968_, lean_object* v___x_1969_, lean_object* v_a_x3f_1970_, lean_object* v___y_1971_){
_start:
{
uint8_t v_isExporting_boxed_1972_; lean_object* v_res_1973_; 
v_isExporting_boxed_1972_ = lean_unbox(v_isExporting_1966_);
v_res_1973_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1965_, v_isExporting_boxed_1972_, v___x_1967_, v___y_1968_, v___x_1969_, v_a_x3f_1970_);
lean_dec(v_a_x3f_1970_);
lean_dec(v___y_1968_);
lean_dec(v___y_1965_);
return v_res_1973_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; 
v___x_1974_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___closed__0);
v___x_1975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1974_);
return v___x_1975_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1(void){
_start:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1976_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
return v___x_1977_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_1978_; 
v___x_1978_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15___redArg();
return v___x_1978_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3(void){
_start:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1979_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1980_, 0, v___x_1979_);
lean_ctor_set(v___x_1980_, 1, v___x_1979_);
return v___x_1980_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1981_ = lean_unsigned_to_nat(0u);
v___x_1982_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1983_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
lean_ctor_set(v___x_1983_, 1, v___x_1982_);
lean_ctor_set(v___x_1983_, 2, v___x_1981_);
return v___x_1983_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5(void){
_start:
{
lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1984_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0);
v___x_1985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1985_, 0, v___x_1984_);
lean_ctor_set(v___x_1985_, 1, v___x_1984_);
return v___x_1985_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6(void){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1986_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_mkCasesOnSameCtorHet_spec__13___closed__0);
v___x_1987_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__5);
v___x_1988_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__4);
v___x_1989_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__3);
v___x_1990_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__0);
v___x_1991_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
v___x_1992_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1991_);
lean_ctor_set(v___x_1992_, 1, v___x_1990_);
lean_ctor_set(v___x_1992_, 2, v___x_1989_);
lean_ctor_set(v___x_1992_, 3, v___x_1990_);
lean_ctor_set(v___x_1992_, 4, v___x_1990_);
lean_ctor_set(v___x_1992_, 5, v___x_1990_);
lean_ctor_set(v___x_1992_, 6, v___x_1988_);
lean_ctor_set(v___x_1992_, 7, v___x_1987_);
lean_ctor_set(v___x_1992_, 8, v___x_1986_);
return v___x_1992_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(lean_object* v_x_1993_, uint8_t v_isExporting_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v___x_2000_; lean_object* v_env_2001_; lean_object* v___x_2002_; uint8_t v_isModule_2003_; 
v___x_2000_ = lean_st_ref_get(v___y_1998_);
v_env_2001_ = lean_ctor_get(v___x_2000_, 0);
lean_inc_ref(v_env_2001_);
lean_dec(v___x_2000_);
v___x_2002_ = l_Lean_Environment_header(v_env_2001_);
v_isModule_2003_ = lean_ctor_get_uint8(v___x_2002_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2002_);
if (v_isModule_2003_ == 0)
{
lean_object* v___x_2004_; 
lean_dec_ref(v_env_2001_);
lean_inc(v___y_1998_);
lean_inc_ref(v___y_1997_);
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
v___x_2004_ = lean_apply_5(v_x_1993_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, lean_box(0));
return v___x_2004_;
}
else
{
uint8_t v_isExporting_2005_; 
v_isExporting_2005_ = lean_ctor_get_uint8(v_env_2001_, sizeof(void*)*13);
lean_dec_ref(v_env_2001_);
if (v_isExporting_1994_ == 0)
{
if (v_isExporting_2005_ == 0)
{
lean_object* v___x_2072_; 
lean_inc(v___y_1998_);
lean_inc_ref(v___y_1997_);
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
v___x_2072_ = lean_apply_5(v_x_1993_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, lean_box(0));
return v___x_2072_;
}
else
{
goto v___jp_2006_;
}
}
else
{
if (v_isExporting_2005_ == 0)
{
goto v___jp_2006_;
}
else
{
lean_object* v___x_2073_; 
lean_inc(v___y_1998_);
lean_inc_ref(v___y_1997_);
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
v___x_2073_ = lean_apply_5(v_x_1993_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, lean_box(0));
return v___x_2073_;
}
}
v___jp_2006_:
{
lean_object* v___x_2007_; lean_object* v_env_2008_; lean_object* v_nextMacroScope_2009_; lean_object* v_ngen_2010_; lean_object* v_auxDeclNGen_2011_; lean_object* v_traceState_2012_; lean_object* v_recordedDeps_2013_; lean_object* v_messages_2014_; lean_object* v_infoState_2015_; lean_object* v_snapshotTasks_2016_; lean_object* v___x_2018_; uint8_t v_isShared_2019_; uint8_t v_isSharedCheck_2070_; 
v___x_2007_ = lean_st_ref_take(v___y_1998_);
v_env_2008_ = lean_ctor_get(v___x_2007_, 0);
v_nextMacroScope_2009_ = lean_ctor_get(v___x_2007_, 1);
v_ngen_2010_ = lean_ctor_get(v___x_2007_, 2);
v_auxDeclNGen_2011_ = lean_ctor_get(v___x_2007_, 3);
v_traceState_2012_ = lean_ctor_get(v___x_2007_, 4);
v_recordedDeps_2013_ = lean_ctor_get(v___x_2007_, 6);
v_messages_2014_ = lean_ctor_get(v___x_2007_, 7);
v_infoState_2015_ = lean_ctor_get(v___x_2007_, 8);
v_snapshotTasks_2016_ = lean_ctor_get(v___x_2007_, 9);
v_isSharedCheck_2070_ = !lean_is_exclusive(v___x_2007_);
if (v_isSharedCheck_2070_ == 0)
{
lean_object* v_unused_2071_; 
v_unused_2071_ = lean_ctor_get(v___x_2007_, 5);
lean_dec(v_unused_2071_);
v___x_2018_ = v___x_2007_;
v_isShared_2019_ = v_isSharedCheck_2070_;
goto v_resetjp_2017_;
}
else
{
lean_inc(v_snapshotTasks_2016_);
lean_inc(v_infoState_2015_);
lean_inc(v_messages_2014_);
lean_inc(v_recordedDeps_2013_);
lean_inc(v_traceState_2012_);
lean_inc(v_auxDeclNGen_2011_);
lean_inc(v_ngen_2010_);
lean_inc(v_nextMacroScope_2009_);
lean_inc(v_env_2008_);
lean_dec(v___x_2007_);
v___x_2018_ = lean_box(0);
v_isShared_2019_ = v_isSharedCheck_2070_;
goto v_resetjp_2017_;
}
v_resetjp_2017_:
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2023_; 
v___x_2020_ = l_Lean_Environment_setExporting(v_env_2008_, v_isExporting_1994_);
v___x_2021_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_2019_ == 0)
{
lean_ctor_set(v___x_2018_, 5, v___x_2021_);
lean_ctor_set(v___x_2018_, 0, v___x_2020_);
v___x_2023_ = v___x_2018_;
goto v_reusejp_2022_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_2020_);
lean_ctor_set(v_reuseFailAlloc_2069_, 1, v_nextMacroScope_2009_);
lean_ctor_set(v_reuseFailAlloc_2069_, 2, v_ngen_2010_);
lean_ctor_set(v_reuseFailAlloc_2069_, 3, v_auxDeclNGen_2011_);
lean_ctor_set(v_reuseFailAlloc_2069_, 4, v_traceState_2012_);
lean_ctor_set(v_reuseFailAlloc_2069_, 5, v___x_2021_);
lean_ctor_set(v_reuseFailAlloc_2069_, 6, v_recordedDeps_2013_);
lean_ctor_set(v_reuseFailAlloc_2069_, 7, v_messages_2014_);
lean_ctor_set(v_reuseFailAlloc_2069_, 8, v_infoState_2015_);
lean_ctor_set(v_reuseFailAlloc_2069_, 9, v_snapshotTasks_2016_);
v___x_2023_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2022_;
}
v_reusejp_2022_:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v_mctx_2026_; lean_object* v_zetaDeltaFVarIds_2027_; lean_object* v_postponed_2028_; lean_object* v_diag_2029_; lean_object* v___x_2031_; uint8_t v_isShared_2032_; uint8_t v_isSharedCheck_2067_; 
v___x_2024_ = lean_st_ref_put(v___y_1998_, v___x_2023_);
v___x_2025_ = lean_st_ref_take(v___y_1996_);
v_mctx_2026_ = lean_ctor_get(v___x_2025_, 0);
v_zetaDeltaFVarIds_2027_ = lean_ctor_get(v___x_2025_, 2);
v_postponed_2028_ = lean_ctor_get(v___x_2025_, 3);
v_diag_2029_ = lean_ctor_get(v___x_2025_, 4);
v_isSharedCheck_2067_ = !lean_is_exclusive(v___x_2025_);
if (v_isSharedCheck_2067_ == 0)
{
lean_object* v_unused_2068_; 
v_unused_2068_ = lean_ctor_get(v___x_2025_, 1);
lean_dec(v_unused_2068_);
v___x_2031_ = v___x_2025_;
v_isShared_2032_ = v_isSharedCheck_2067_;
goto v_resetjp_2030_;
}
else
{
lean_inc(v_diag_2029_);
lean_inc(v_postponed_2028_);
lean_inc(v_zetaDeltaFVarIds_2027_);
lean_inc(v_mctx_2026_);
lean_dec(v___x_2025_);
v___x_2031_ = lean_box(0);
v_isShared_2032_ = v_isSharedCheck_2067_;
goto v_resetjp_2030_;
}
v_resetjp_2030_:
{
lean_object* v___x_2033_; lean_object* v___x_2035_; 
v___x_2033_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2032_ == 0)
{
lean_ctor_set(v___x_2031_, 1, v___x_2033_);
v___x_2035_ = v___x_2031_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v_mctx_2026_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v___x_2033_);
lean_ctor_set(v_reuseFailAlloc_2066_, 2, v_zetaDeltaFVarIds_2027_);
lean_ctor_set(v_reuseFailAlloc_2066_, 3, v_postponed_2028_);
lean_ctor_set(v_reuseFailAlloc_2066_, 4, v_diag_2029_);
v___x_2035_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
lean_object* v___x_2036_; lean_object* v_r_2037_; 
v___x_2036_ = lean_st_ref_put(v___y_1996_, v___x_2035_);
lean_inc(v___y_1998_);
lean_inc_ref(v___y_1997_);
lean_inc(v___y_1996_);
lean_inc_ref(v___y_1995_);
v_r_2037_ = lean_apply_5(v_x_1993_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_, lean_box(0));
if (lean_obj_tag(v_r_2037_) == 0)
{
lean_object* v_a_2038_; lean_object* v___x_2040_; uint8_t v_isShared_2041_; uint8_t v_isSharedCheck_2054_; 
v_a_2038_ = lean_ctor_get(v_r_2037_, 0);
v_isSharedCheck_2054_ = !lean_is_exclusive(v_r_2037_);
if (v_isSharedCheck_2054_ == 0)
{
v___x_2040_ = v_r_2037_;
v_isShared_2041_ = v_isSharedCheck_2054_;
goto v_resetjp_2039_;
}
else
{
lean_inc(v_a_2038_);
lean_dec(v_r_2037_);
v___x_2040_ = lean_box(0);
v_isShared_2041_ = v_isSharedCheck_2054_;
goto v_resetjp_2039_;
}
v_resetjp_2039_:
{
lean_object* v___x_2043_; 
lean_inc(v_a_2038_);
if (v_isShared_2041_ == 0)
{
lean_ctor_set_tag(v___x_2040_, 1);
v___x_2043_ = v___x_2040_;
goto v_reusejp_2042_;
}
else
{
lean_object* v_reuseFailAlloc_2053_; 
v_reuseFailAlloc_2053_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2053_, 0, v_a_2038_);
v___x_2043_ = v_reuseFailAlloc_2053_;
goto v_reusejp_2042_;
}
v_reusejp_2042_:
{
lean_object* v___x_2044_; lean_object* v___x_2046_; uint8_t v_isShared_2047_; uint8_t v_isSharedCheck_2051_; 
v___x_2044_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1998_, v_isExporting_2005_, v___x_2021_, v___y_1996_, v___x_2033_, v___x_2043_);
lean_dec_ref(v___x_2043_);
v_isSharedCheck_2051_ = !lean_is_exclusive(v___x_2044_);
if (v_isSharedCheck_2051_ == 0)
{
lean_object* v_unused_2052_; 
v_unused_2052_ = lean_ctor_get(v___x_2044_, 0);
lean_dec(v_unused_2052_);
v___x_2046_ = v___x_2044_;
v_isShared_2047_ = v_isSharedCheck_2051_;
goto v_resetjp_2045_;
}
else
{
lean_dec(v___x_2044_);
v___x_2046_ = lean_box(0);
v_isShared_2047_ = v_isSharedCheck_2051_;
goto v_resetjp_2045_;
}
v_resetjp_2045_:
{
lean_object* v___x_2049_; 
if (v_isShared_2047_ == 0)
{
lean_ctor_set(v___x_2046_, 0, v_a_2038_);
v___x_2049_ = v___x_2046_;
goto v_reusejp_2048_;
}
else
{
lean_object* v_reuseFailAlloc_2050_; 
v_reuseFailAlloc_2050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2050_, 0, v_a_2038_);
v___x_2049_ = v_reuseFailAlloc_2050_;
goto v_reusejp_2048_;
}
v_reusejp_2048_:
{
return v___x_2049_;
}
}
}
}
}
else
{
lean_object* v_a_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2064_; 
v_a_2055_ = lean_ctor_get(v_r_2037_, 0);
lean_inc(v_a_2055_);
lean_dec_ref_known(v_r_2037_, 1);
v___x_2056_ = lean_box(0);
v___x_2057_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___lam__0(v___y_1998_, v_isExporting_2005_, v___x_2021_, v___y_1996_, v___x_2033_, v___x_2056_);
v_isSharedCheck_2064_ = !lean_is_exclusive(v___x_2057_);
if (v_isSharedCheck_2064_ == 0)
{
lean_object* v_unused_2065_; 
v_unused_2065_ = lean_ctor_get(v___x_2057_, 0);
lean_dec(v_unused_2065_);
v___x_2059_ = v___x_2057_;
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
else
{
lean_dec(v___x_2057_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2064_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v___x_2062_; 
if (v_isShared_2060_ == 0)
{
lean_ctor_set_tag(v___x_2059_, 1);
lean_ctor_set(v___x_2059_, 0, v_a_2055_);
v___x_2062_ = v___x_2059_;
goto v_reusejp_2061_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v_a_2055_);
v___x_2062_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2061_;
}
v_reusejp_2061_:
{
return v___x_2062_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___boxed(lean_object* v_x_2074_, lean_object* v_isExporting_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_){
_start:
{
uint8_t v_isExporting_boxed_2081_; lean_object* v_res_2082_; 
v_isExporting_boxed_2081_ = lean_unbox(v_isExporting_2075_);
v_res_2082_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_x_2074_, v_isExporting_boxed_2081_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_);
lean_dec(v___y_2079_);
lean_dec_ref(v___y_2078_);
lean_dec(v___y_2077_);
lean_dec_ref(v___y_2076_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(lean_object* v_declName_2083_, uint8_t v_s_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_){
_start:
{
lean_object* v___x_2088_; lean_object* v_env_2089_; lean_object* v_nextMacroScope_2090_; lean_object* v_ngen_2091_; lean_object* v_auxDeclNGen_2092_; lean_object* v_traceState_2093_; lean_object* v_recordedDeps_2094_; lean_object* v_messages_2095_; lean_object* v_infoState_2096_; lean_object* v_snapshotTasks_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2126_; 
v___x_2088_ = lean_st_ref_take(v___y_2086_);
v_env_2089_ = lean_ctor_get(v___x_2088_, 0);
v_nextMacroScope_2090_ = lean_ctor_get(v___x_2088_, 1);
v_ngen_2091_ = lean_ctor_get(v___x_2088_, 2);
v_auxDeclNGen_2092_ = lean_ctor_get(v___x_2088_, 3);
v_traceState_2093_ = lean_ctor_get(v___x_2088_, 4);
v_recordedDeps_2094_ = lean_ctor_get(v___x_2088_, 6);
v_messages_2095_ = lean_ctor_get(v___x_2088_, 7);
v_infoState_2096_ = lean_ctor_get(v___x_2088_, 8);
v_snapshotTasks_2097_ = lean_ctor_get(v___x_2088_, 9);
v_isSharedCheck_2126_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2126_ == 0)
{
lean_object* v_unused_2127_; 
v_unused_2127_ = lean_ctor_get(v___x_2088_, 5);
lean_dec(v_unused_2127_);
v___x_2099_ = v___x_2088_;
v_isShared_2100_ = v_isSharedCheck_2126_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_snapshotTasks_2097_);
lean_inc(v_infoState_2096_);
lean_inc(v_messages_2095_);
lean_inc(v_recordedDeps_2094_);
lean_inc(v_traceState_2093_);
lean_inc(v_auxDeclNGen_2092_);
lean_inc(v_ngen_2091_);
lean_inc(v_nextMacroScope_2090_);
lean_inc(v_env_2089_);
lean_dec(v___x_2088_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2126_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
uint8_t v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2106_; 
v___x_2101_ = 0;
v___x_2102_ = lean_box(0);
v___x_2103_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_2089_, v_declName_2083_, v_s_2084_, v___x_2101_, v___x_2102_);
v___x_2104_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 5, v___x_2104_);
lean_ctor_set(v___x_2099_, 0, v___x_2103_);
v___x_2106_ = v___x_2099_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2125_; 
v_reuseFailAlloc_2125_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2125_, 0, v___x_2103_);
lean_ctor_set(v_reuseFailAlloc_2125_, 1, v_nextMacroScope_2090_);
lean_ctor_set(v_reuseFailAlloc_2125_, 2, v_ngen_2091_);
lean_ctor_set(v_reuseFailAlloc_2125_, 3, v_auxDeclNGen_2092_);
lean_ctor_set(v_reuseFailAlloc_2125_, 4, v_traceState_2093_);
lean_ctor_set(v_reuseFailAlloc_2125_, 5, v___x_2104_);
lean_ctor_set(v_reuseFailAlloc_2125_, 6, v_recordedDeps_2094_);
lean_ctor_set(v_reuseFailAlloc_2125_, 7, v_messages_2095_);
lean_ctor_set(v_reuseFailAlloc_2125_, 8, v_infoState_2096_);
lean_ctor_set(v_reuseFailAlloc_2125_, 9, v_snapshotTasks_2097_);
v___x_2106_ = v_reuseFailAlloc_2125_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v_mctx_2109_; lean_object* v_zetaDeltaFVarIds_2110_; lean_object* v_postponed_2111_; lean_object* v_diag_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2123_; 
v___x_2107_ = lean_st_ref_put(v___y_2086_, v___x_2106_);
v___x_2108_ = lean_st_ref_take(v___y_2085_);
v_mctx_2109_ = lean_ctor_get(v___x_2108_, 0);
v_zetaDeltaFVarIds_2110_ = lean_ctor_get(v___x_2108_, 2);
v_postponed_2111_ = lean_ctor_get(v___x_2108_, 3);
v_diag_2112_ = lean_ctor_get(v___x_2108_, 4);
v_isSharedCheck_2123_ = !lean_is_exclusive(v___x_2108_);
if (v_isSharedCheck_2123_ == 0)
{
lean_object* v_unused_2124_; 
v_unused_2124_ = lean_ctor_get(v___x_2108_, 1);
lean_dec(v_unused_2124_);
v___x_2114_ = v___x_2108_;
v_isShared_2115_ = v_isSharedCheck_2123_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_diag_2112_);
lean_inc(v_postponed_2111_);
lean_inc(v_zetaDeltaFVarIds_2110_);
lean_inc(v_mctx_2109_);
lean_dec(v___x_2108_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2123_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2119_; 
v___x_2116_ = lean_box(0);
v___x_2117_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 1, v___x_2117_);
v___x_2119_ = v___x_2114_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_mctx_2109_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v___x_2117_);
lean_ctor_set(v_reuseFailAlloc_2122_, 2, v_zetaDeltaFVarIds_2110_);
lean_ctor_set(v_reuseFailAlloc_2122_, 3, v_postponed_2111_);
lean_ctor_set(v_reuseFailAlloc_2122_, 4, v_diag_2112_);
v___x_2119_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
lean_object* v___x_2120_; lean_object* v___x_2121_; 
v___x_2120_ = lean_st_ref_put(v___y_2085_, v___x_2119_);
v___x_2121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2116_);
return v___x_2121_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___boxed(lean_object* v_declName_2128_, lean_object* v_s_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_){
_start:
{
uint8_t v_s_boxed_2133_; lean_object* v_res_2134_; 
v_s_boxed_2133_ = lean_unbox(v_s_2129_);
v_res_2134_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2128_, v_s_boxed_2133_, v___y_2130_, v___y_2131_);
lean_dec(v___y_2131_);
lean_dec(v___y_2130_);
return v_res_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(lean_object* v_declName_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_){
_start:
{
uint8_t v___x_2141_; lean_object* v___x_2142_; 
v___x_2141_ = 0;
v___x_2142_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2135_, v___x_2141_, v___y_2137_, v___y_2139_);
return v___x_2142_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15___boxed(lean_object* v_declName_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_){
_start:
{
lean_object* v_res_2149_; 
v_res_2149_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(v_declName_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
lean_dec(v___y_2147_);
lean_dec_ref(v___y_2146_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
return v_res_2149_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(lean_object* v_constName_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v___x_2156_; lean_object* v_env_2157_; uint8_t v___x_2158_; lean_object* v___x_2159_; 
v___x_2156_ = lean_st_ref_get(v___y_2154_);
v_env_2157_ = lean_ctor_get(v___x_2156_, 0);
lean_inc_ref(v_env_2157_);
lean_dec(v___x_2156_);
v___x_2158_ = 0;
lean_inc(v_constName_2150_);
v___x_2159_ = l_Lean_Environment_find_x3f(v_env_2157_, v_constName_2150_, v___x_2158_);
if (lean_obj_tag(v___x_2159_) == 0)
{
lean_object* v___x_2160_; 
v___x_2160_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_);
return v___x_2160_;
}
else
{
lean_object* v_val_2161_; lean_object* v___x_2163_; uint8_t v_isShared_2164_; uint8_t v_isSharedCheck_2168_; 
lean_dec(v_constName_2150_);
v_val_2161_ = lean_ctor_get(v___x_2159_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2159_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2163_ = v___x_2159_;
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
else
{
lean_inc(v_val_2161_);
lean_dec(v___x_2159_);
v___x_2163_ = lean_box(0);
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
v_resetjp_2162_:
{
lean_object* v___x_2166_; 
if (v_isShared_2164_ == 0)
{
lean_ctor_set_tag(v___x_2163_, 0);
v___x_2166_ = v___x_2163_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_val_2161_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
return v___x_2166_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0___boxed(lean_object* v_constName_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_){
_start:
{
lean_object* v_res_2175_; 
v_res_2175_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_constName_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_);
lean_dec(v___y_2173_);
lean_dec_ref(v___y_2172_);
lean_dec(v___y_2171_);
lean_dec_ref(v___y_2170_);
return v_res_2175_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1(void){
_start:
{
lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2177_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__0));
v___x_2178_ = l_Lean_stringToMessageData(v___x_2177_);
return v___x_2178_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3(void){
_start:
{
lean_object* v___x_2180_; lean_object* v___x_2181_; 
v___x_2180_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__2));
v___x_2181_ = l_Lean_stringToMessageData(v___x_2180_);
return v___x_2181_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5(void){
_start:
{
lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___x_2183_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__4));
v___x_2184_ = l_Lean_stringToMessageData(v___x_2183_);
return v___x_2184_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7(void){
_start:
{
lean_object* v___x_2186_; lean_object* v___x_2187_; 
v___x_2186_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__6));
v___x_2187_ = l_Lean_stringToMessageData(v___x_2186_);
return v___x_2187_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(lean_object* v_attrName_2188_, lean_object* v_declName_2189_, lean_object* v_asyncPrefix_x3f_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_){
_start:
{
lean_object* v___y_2197_; 
if (lean_obj_tag(v_asyncPrefix_x3f_2190_) == 0)
{
lean_object* v___x_2210_; 
v___x_2210_ = l_Lean_MessageData_nil;
v___y_2197_ = v___x_2210_;
goto v___jp_2196_;
}
else
{
lean_object* v_val_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; 
v_val_2211_ = lean_ctor_get(v_asyncPrefix_x3f_2190_, 0);
lean_inc(v_val_2211_);
lean_dec_ref_known(v_asyncPrefix_x3f_2190_, 1);
v___x_2212_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7);
v___x_2213_ = l_Lean_MessageData_ofName(v_val_2211_);
v___x_2214_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2214_, 0, v___x_2212_);
lean_ctor_set(v___x_2214_, 1, v___x_2213_);
v___x_2215_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg___closed__3);
v___x_2216_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2214_);
lean_ctor_set(v___x_2216_, 1, v___x_2215_);
v___y_2197_ = v___x_2216_;
goto v___jp_2196_;
}
v___jp_2196_:
{
lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; uint8_t v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; 
v___x_2198_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1);
v___x_2199_ = l_Lean_MessageData_ofName(v_attrName_2188_);
v___x_2200_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2198_);
lean_ctor_set(v___x_2200_, 1, v___x_2199_);
v___x_2201_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3);
v___x_2202_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2202_, 0, v___x_2200_);
lean_ctor_set(v___x_2202_, 1, v___x_2201_);
v___x_2203_ = 0;
v___x_2204_ = l_Lean_MessageData_ofConstName(v_declName_2189_, v___x_2203_);
v___x_2205_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2205_, 0, v___x_2202_);
lean_ctor_set(v___x_2205_, 1, v___x_2204_);
v___x_2206_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5);
v___x_2207_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2207_, 0, v___x_2205_);
lean_ctor_set(v___x_2207_, 1, v___x_2206_);
v___x_2208_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2208_, 0, v___x_2207_);
lean_ctor_set(v___x_2208_, 1, v___y_2197_);
v___x_2209_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_2208_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_);
return v___x_2209_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___boxed(lean_object* v_attrName_2217_, lean_object* v_declName_2218_, lean_object* v_asyncPrefix_x3f_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_){
_start:
{
lean_object* v_res_2225_; 
v_res_2225_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_attrName_2217_, v_declName_2218_, v_asyncPrefix_x3f_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_);
lean_dec(v___y_2223_);
lean_dec_ref(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
return v_res_2225_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0(lean_object* v_addEntryFn_2226_, lean_object* v_decl_2227_, lean_object* v_s_2228_){
_start:
{
lean_object* v_importedEntries_2229_; lean_object* v_state_2230_; lean_object* v___x_2232_; uint8_t v_isShared_2233_; uint8_t v_isSharedCheck_2238_; 
v_importedEntries_2229_ = lean_ctor_get(v_s_2228_, 0);
v_state_2230_ = lean_ctor_get(v_s_2228_, 1);
v_isSharedCheck_2238_ = !lean_is_exclusive(v_s_2228_);
if (v_isSharedCheck_2238_ == 0)
{
v___x_2232_ = v_s_2228_;
v_isShared_2233_ = v_isSharedCheck_2238_;
goto v_resetjp_2231_;
}
else
{
lean_inc(v_state_2230_);
lean_inc(v_importedEntries_2229_);
lean_dec(v_s_2228_);
v___x_2232_ = lean_box(0);
v_isShared_2233_ = v_isSharedCheck_2238_;
goto v_resetjp_2231_;
}
v_resetjp_2231_:
{
lean_object* v_state_2234_; lean_object* v___x_2236_; 
v_state_2234_ = lean_apply_2(v_addEntryFn_2226_, v_state_2230_, v_decl_2227_);
if (v_isShared_2233_ == 0)
{
lean_ctor_set(v___x_2232_, 1, v_state_2234_);
v___x_2236_ = v___x_2232_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2237_; 
v_reuseFailAlloc_2237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2237_, 0, v_importedEntries_2229_);
lean_ctor_set(v_reuseFailAlloc_2237_, 1, v_state_2234_);
v___x_2236_ = v_reuseFailAlloc_2237_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
return v___x_2236_;
}
}
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1(void){
_start:
{
lean_object* v___x_2240_; lean_object* v___x_2241_; 
v___x_2240_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0));
v___x_2241_ = l_Lean_stringToMessageData(v___x_2240_);
return v___x_2241_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(lean_object* v_attrName_2242_, lean_object* v_declName_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_){
_start:
{
lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; uint8_t v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; 
v___x_2249_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1);
v___x_2250_ = l_Lean_MessageData_ofName(v_attrName_2242_);
v___x_2251_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2249_);
lean_ctor_set(v___x_2251_, 1, v___x_2250_);
v___x_2252_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3);
v___x_2253_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2251_);
lean_ctor_set(v___x_2253_, 1, v___x_2252_);
v___x_2254_ = 0;
v___x_2255_ = l_Lean_MessageData_ofConstName(v_declName_2243_, v___x_2254_);
v___x_2256_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2256_, 0, v___x_2253_);
lean_ctor_set(v___x_2256_, 1, v___x_2255_);
v___x_2257_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1);
v___x_2258_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2256_);
lean_ctor_set(v___x_2258_, 1, v___x_2257_);
v___x_2259_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_2258_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
return v___x_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___boxed(lean_object* v_attrName_2260_, lean_object* v_declName_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_){
_start:
{
lean_object* v_res_2267_; 
v_res_2267_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_attrName_2260_, v_declName_2261_, v___y_2262_, v___y_2263_, v___y_2264_, v___y_2265_);
lean_dec(v___y_2265_);
lean_dec_ref(v___y_2264_);
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(lean_object* v_attr_2268_, lean_object* v_decl_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_){
_start:
{
lean_object* v___y_2276_; lean_object* v___y_2277_; lean_object* v___y_2278_; lean_object* v___y_2279_; lean_object* v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2283_; lean_object* v___y_2284_; lean_object* v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___x_2330_; lean_object* v_env_2331_; lean_object* v___y_2333_; lean_object* v___y_2334_; lean_object* v___y_2335_; lean_object* v___y_2336_; lean_object* v___x_2346_; 
v___x_2330_ = lean_st_ref_get(v___y_2273_);
v_env_2331_ = lean_ctor_get(v___x_2330_, 0);
lean_inc_ref(v_env_2331_);
lean_dec(v___x_2330_);
v___x_2346_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2331_, v_decl_2269_);
if (lean_obj_tag(v___x_2346_) == 0)
{
v___y_2333_ = v___y_2270_;
v___y_2334_ = v___y_2271_;
v___y_2335_ = v___y_2272_;
v___y_2336_ = v___y_2273_;
goto v___jp_2332_;
}
else
{
lean_object* v_attr_2347_; lean_object* v_toAttributeImplCore_2348_; lean_object* v_name_2349_; lean_object* v___x_2350_; 
lean_dec_ref_known(v___x_2346_, 1);
lean_dec_ref(v_env_2331_);
v_attr_2347_ = lean_ctor_get(v_attr_2268_, 0);
lean_inc_ref(v_attr_2347_);
lean_dec_ref(v_attr_2268_);
v_toAttributeImplCore_2348_ = lean_ctor_get(v_attr_2347_, 0);
lean_inc_ref(v_toAttributeImplCore_2348_);
lean_dec_ref(v_attr_2347_);
v_name_2349_ = lean_ctor_get(v_toAttributeImplCore_2348_, 1);
lean_inc(v_name_2349_);
lean_dec_ref(v_toAttributeImplCore_2348_);
v___x_2350_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_name_2349_, v_decl_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_);
return v___x_2350_;
}
v___jp_2275_:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v_mctx_2291_; lean_object* v_zetaDeltaFVarIds_2292_; lean_object* v_postponed_2293_; lean_object* v_diag_2294_; lean_object* v___x_2296_; uint8_t v_isShared_2297_; uint8_t v_isSharedCheck_2305_; 
v___x_2287_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
v___x_2288_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2288_, 0, v___y_2286_);
lean_ctor_set(v___x_2288_, 1, v___y_2278_);
lean_ctor_set(v___x_2288_, 2, v___y_2284_);
lean_ctor_set(v___x_2288_, 3, v___y_2277_);
lean_ctor_set(v___x_2288_, 4, v___y_2283_);
lean_ctor_set(v___x_2288_, 5, v___x_2287_);
lean_ctor_set(v___x_2288_, 6, v___y_2279_);
lean_ctor_set(v___x_2288_, 7, v___y_2281_);
lean_ctor_set(v___x_2288_, 8, v___y_2282_);
lean_ctor_set(v___x_2288_, 9, v___y_2276_);
v___x_2289_ = lean_st_ref_put(v___y_2285_, v___x_2288_);
v___x_2290_ = lean_st_ref_take(v___y_2280_);
v_mctx_2291_ = lean_ctor_get(v___x_2290_, 0);
v_zetaDeltaFVarIds_2292_ = lean_ctor_get(v___x_2290_, 2);
v_postponed_2293_ = lean_ctor_get(v___x_2290_, 3);
v_diag_2294_ = lean_ctor_get(v___x_2290_, 4);
v_isSharedCheck_2305_ = !lean_is_exclusive(v___x_2290_);
if (v_isSharedCheck_2305_ == 0)
{
lean_object* v_unused_2306_; 
v_unused_2306_ = lean_ctor_get(v___x_2290_, 1);
lean_dec(v_unused_2306_);
v___x_2296_ = v___x_2290_;
v_isShared_2297_ = v_isSharedCheck_2305_;
goto v_resetjp_2295_;
}
else
{
lean_inc(v_diag_2294_);
lean_inc(v_postponed_2293_);
lean_inc(v_zetaDeltaFVarIds_2292_);
lean_inc(v_mctx_2291_);
lean_dec(v___x_2290_);
v___x_2296_ = lean_box(0);
v_isShared_2297_ = v_isSharedCheck_2305_;
goto v_resetjp_2295_;
}
v_resetjp_2295_:
{
lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2301_; 
v___x_2298_ = lean_box(0);
v___x_2299_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2297_ == 0)
{
lean_ctor_set(v___x_2296_, 1, v___x_2299_);
v___x_2301_ = v___x_2296_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v_mctx_2291_);
lean_ctor_set(v_reuseFailAlloc_2304_, 1, v___x_2299_);
lean_ctor_set(v_reuseFailAlloc_2304_, 2, v_zetaDeltaFVarIds_2292_);
lean_ctor_set(v_reuseFailAlloc_2304_, 3, v_postponed_2293_);
lean_ctor_set(v_reuseFailAlloc_2304_, 4, v_diag_2294_);
v___x_2301_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2300_;
}
v_reusejp_2300_:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2302_ = lean_st_ref_put(v___y_2280_, v___x_2301_);
v___x_2303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2303_, 0, v___x_2298_);
return v___x_2303_;
}
}
}
v___jp_2307_:
{
lean_object* v___x_2310_; lean_object* v_ext_2311_; lean_object* v_toEnvExtension_2312_; lean_object* v_env_2313_; lean_object* v_nextMacroScope_2314_; lean_object* v_ngen_2315_; lean_object* v_auxDeclNGen_2316_; lean_object* v_traceState_2317_; lean_object* v_recordedDeps_2318_; lean_object* v_messages_2319_; lean_object* v_infoState_2320_; lean_object* v_snapshotTasks_2321_; lean_object* v_addEntryFn_2322_; lean_object* v_asyncMode_2323_; uint8_t v_logWrites_2324_; lean_object* v___f_2325_; uint8_t v___x_2326_; 
v___x_2310_ = lean_st_ref_take(v___y_2309_);
v_ext_2311_ = lean_ctor_get(v_attr_2268_, 1);
lean_inc_ref(v_ext_2311_);
lean_dec_ref(v_attr_2268_);
v_toEnvExtension_2312_ = lean_ctor_get(v_ext_2311_, 0);
lean_inc_ref(v_toEnvExtension_2312_);
v_env_2313_ = lean_ctor_get(v___x_2310_, 0);
lean_inc_ref(v_env_2313_);
v_nextMacroScope_2314_ = lean_ctor_get(v___x_2310_, 1);
lean_inc(v_nextMacroScope_2314_);
v_ngen_2315_ = lean_ctor_get(v___x_2310_, 2);
lean_inc_ref(v_ngen_2315_);
v_auxDeclNGen_2316_ = lean_ctor_get(v___x_2310_, 3);
lean_inc_ref(v_auxDeclNGen_2316_);
v_traceState_2317_ = lean_ctor_get(v___x_2310_, 4);
lean_inc_ref(v_traceState_2317_);
v_recordedDeps_2318_ = lean_ctor_get(v___x_2310_, 6);
lean_inc_ref(v_recordedDeps_2318_);
v_messages_2319_ = lean_ctor_get(v___x_2310_, 7);
lean_inc_ref(v_messages_2319_);
v_infoState_2320_ = lean_ctor_get(v___x_2310_, 8);
lean_inc_ref(v_infoState_2320_);
v_snapshotTasks_2321_ = lean_ctor_get(v___x_2310_, 9);
lean_inc_ref(v_snapshotTasks_2321_);
lean_dec(v___x_2310_);
v_addEntryFn_2322_ = lean_ctor_get(v_ext_2311_, 3);
lean_inc(v_addEntryFn_2322_);
lean_dec_ref(v_ext_2311_);
v_asyncMode_2323_ = lean_ctor_get(v_toEnvExtension_2312_, 2);
lean_inc(v_asyncMode_2323_);
v_logWrites_2324_ = lean_ctor_get_uint8(v_toEnvExtension_2312_, sizeof(void*)*6);
lean_inc(v_decl_2269_);
v___f_2325_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0), 3, 2);
lean_closure_set(v___f_2325_, 0, v_addEntryFn_2322_);
lean_closure_set(v___f_2325_, 1, v_decl_2269_);
v___x_2326_ = 1;
if (v_logWrites_2324_ == 0)
{
lean_object* v___x_2327_; 
v___x_2327_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2312_, v_env_2313_, v___f_2325_, v_asyncMode_2323_, v_decl_2269_, v___x_2326_);
lean_dec(v_asyncMode_2323_);
v___y_2276_ = v_snapshotTasks_2321_;
v___y_2277_ = v_auxDeclNGen_2316_;
v___y_2278_ = v_nextMacroScope_2314_;
v___y_2279_ = v_recordedDeps_2318_;
v___y_2280_ = v___y_2308_;
v___y_2281_ = v_messages_2319_;
v___y_2282_ = v_infoState_2320_;
v___y_2283_ = v_traceState_2317_;
v___y_2284_ = v_ngen_2315_;
v___y_2285_ = v___y_2309_;
v___y_2286_ = v___x_2327_;
goto v___jp_2275_;
}
else
{
lean_object* v___x_2328_; lean_object* v___x_2329_; 
lean_inc_ref(v_toEnvExtension_2312_);
v___x_2328_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2312_, v_env_2313_);
lean_dec_ref(v_env_2313_);
v___x_2329_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2312_, v___x_2328_, v___f_2325_, v_asyncMode_2323_, v_decl_2269_, v___x_2326_);
lean_dec(v_asyncMode_2323_);
v___y_2276_ = v_snapshotTasks_2321_;
v___y_2277_ = v_auxDeclNGen_2316_;
v___y_2278_ = v_nextMacroScope_2314_;
v___y_2279_ = v_recordedDeps_2318_;
v___y_2280_ = v___y_2308_;
v___y_2281_ = v_messages_2319_;
v___y_2282_ = v_infoState_2320_;
v___y_2283_ = v_traceState_2317_;
v___y_2284_ = v_ngen_2315_;
v___y_2285_ = v___y_2309_;
v___y_2286_ = v___x_2329_;
goto v___jp_2275_;
}
}
v___jp_2332_:
{
lean_object* v_ext_2337_; lean_object* v_toEnvExtension_2338_; lean_object* v_attr_2339_; lean_object* v_asyncMode_2340_; uint8_t v___x_2341_; 
v_ext_2337_ = lean_ctor_get(v_attr_2268_, 1);
v_toEnvExtension_2338_ = lean_ctor_get(v_ext_2337_, 0);
v_attr_2339_ = lean_ctor_get(v_attr_2268_, 0);
v_asyncMode_2340_ = lean_ctor_get(v_toEnvExtension_2338_, 2);
lean_inc(v_decl_2269_);
lean_inc_ref(v_env_2331_);
v___x_2341_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2331_, v_decl_2269_, v_asyncMode_2340_);
if (v___x_2341_ == 0)
{
lean_object* v_toAttributeImplCore_2342_; lean_object* v_name_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; 
lean_inc_ref(v_attr_2339_);
lean_dec_ref(v_attr_2268_);
v_toAttributeImplCore_2342_ = lean_ctor_get(v_attr_2339_, 0);
lean_inc_ref(v_toAttributeImplCore_2342_);
lean_dec_ref(v_attr_2339_);
v_name_2343_ = lean_ctor_get(v_toAttributeImplCore_2342_, 1);
lean_inc(v_name_2343_);
lean_dec_ref(v_toAttributeImplCore_2342_);
v___x_2344_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2331_);
v___x_2345_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_name_2343_, v_decl_2269_, v___x_2344_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_);
return v___x_2345_;
}
else
{
lean_dec_ref(v_env_2331_);
v___y_2308_ = v___y_2334_;
v___y_2309_ = v___y_2336_;
goto v___jp_2307_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___boxed(lean_object* v_attr_2351_, lean_object* v_decl_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_){
_start:
{
lean_object* v_res_2358_; 
v_res_2358_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v_attr_2351_, v_decl_2352_, v___y_2353_, v___y_2354_, v___y_2355_, v___y_2356_);
lean_dec(v___y_2356_);
lean_dec_ref(v___y_2355_);
lean_dec(v___y_2354_);
lean_dec_ref(v___y_2353_);
return v_res_2358_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtorHet___closed__3(void){
_start:
{
lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; 
v___x_2362_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__2));
v___x_2363_ = lean_unsigned_to_nat(58u);
v___x_2364_ = lean_unsigned_to_nat(33u);
v___x_2365_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__1));
v___x_2366_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_2367_ = l_mkPanicMessageWithDecl(v___x_2366_, v___x_2365_, v___x_2364_, v___x_2363_, v___x_2362_);
return v___x_2367_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtorHet___closed__5(void){
_start:
{
lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2369_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__4));
v___x_2370_ = lean_unsigned_to_nat(60u);
v___x_2371_ = lean_unsigned_to_nat(30u);
v___x_2372_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__1));
v___x_2373_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_2374_ = l_mkPanicMessageWithDecl(v___x_2373_, v___x_2372_, v___x_2371_, v___x_2370_, v___x_2369_);
return v___x_2374_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet(lean_object* v_declName_2375_, lean_object* v_indName_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_){
_start:
{
lean_object* v___x_2382_; 
lean_inc(v_indName_2376_);
v___x_2382_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_indName_2376_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
if (lean_obj_tag(v___x_2382_) == 0)
{
lean_object* v_a_2383_; 
v_a_2383_ = lean_ctor_get(v___x_2382_, 0);
lean_inc(v_a_2383_);
lean_dec_ref_known(v___x_2382_, 1);
if (lean_obj_tag(v_a_2383_) == 5)
{
lean_object* v_val_2384_; lean_object* v___x_2386_; uint8_t v_isShared_2387_; uint8_t v_isSharedCheck_2574_; 
v_val_2384_ = lean_ctor_get(v_a_2383_, 0);
v_isSharedCheck_2574_ = !lean_is_exclusive(v_a_2383_);
if (v_isSharedCheck_2574_ == 0)
{
v___x_2386_ = v_a_2383_;
v_isShared_2387_ = v_isSharedCheck_2574_;
goto v_resetjp_2385_;
}
else
{
lean_inc(v_val_2384_);
lean_dec(v_a_2383_);
v___x_2386_ = lean_box(0);
v_isShared_2387_ = v_isSharedCheck_2574_;
goto v_resetjp_2385_;
}
v_resetjp_2385_:
{
lean_object* v___x_2388_; lean_object* v___x_2389_; 
lean_inc(v_indName_2376_);
v___x_2388_ = l_Lean_mkCasesOnName(v_indName_2376_);
lean_inc(v___x_2388_);
v___x_2389_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v___x_2388_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
if (lean_obj_tag(v___x_2389_) == 0)
{
lean_object* v_a_2390_; lean_object* v_name_2391_; lean_object* v_levelParams_2392_; lean_object* v_type_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; 
v_a_2390_ = lean_ctor_get(v___x_2389_, 0);
lean_inc(v_a_2390_);
lean_dec_ref_known(v___x_2389_, 1);
v_name_2391_ = lean_ctor_get(v_a_2390_, 0);
lean_inc(v_name_2391_);
v_levelParams_2392_ = lean_ctor_get(v_a_2390_, 1);
lean_inc_n(v_levelParams_2392_, 2);
v_type_2393_ = lean_ctor_get(v_a_2390_, 2);
lean_inc_ref(v_type_2393_);
lean_dec(v_a_2390_);
v___x_2394_ = lean_box(0);
v___x_2395_ = l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(v_levelParams_2392_, v___x_2394_);
if (lean_obj_tag(v___x_2395_) == 1)
{
lean_object* v_head_2396_; lean_object* v_tail_2397_; lean_object* v_numParams_2398_; lean_object* v_numIndices_2399_; lean_object* v_ctors_2400_; lean_object* v___f_2401_; lean_object* v___x_2403_; 
v_head_2396_ = lean_ctor_get(v___x_2395_, 0);
lean_inc(v_head_2396_);
v_tail_2397_ = lean_ctor_get(v___x_2395_, 1);
lean_inc(v_tail_2397_);
v_numParams_2398_ = lean_ctor_get(v_val_2384_, 1);
lean_inc_n(v_numParams_2398_, 2);
v_numIndices_2399_ = lean_ctor_get(v_val_2384_, 2);
lean_inc(v_numIndices_2399_);
v_ctors_2400_ = lean_ctor_get(v_val_2384_, 4);
lean_inc(v_ctors_2400_);
v___f_2401_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__6___boxed), 17, 10);
lean_closure_set(v___f_2401_, 0, v_numIndices_2399_);
lean_closure_set(v___f_2401_, 1, v_head_2396_);
lean_closure_set(v___f_2401_, 2, v_ctors_2400_);
lean_closure_set(v___f_2401_, 3, v_indName_2376_);
lean_closure_set(v___f_2401_, 4, v_tail_2397_);
lean_closure_set(v___f_2401_, 5, v_name_2391_);
lean_closure_set(v___f_2401_, 6, v___x_2395_);
lean_closure_set(v___f_2401_, 7, v_numParams_2398_);
lean_closure_set(v___f_2401_, 8, v_val_2384_);
lean_closure_set(v___f_2401_, 9, v___x_2388_);
if (v_isShared_2387_ == 0)
{
lean_ctor_set_tag(v___x_2386_, 1);
lean_ctor_set(v___x_2386_, 0, v_numParams_2398_);
v___x_2403_ = v___x_2386_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2563_; 
v_reuseFailAlloc_2563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2563_, 0, v_numParams_2398_);
v___x_2403_ = v_reuseFailAlloc_2563_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
uint8_t v___x_2404_; lean_object* v___x_2405_; 
v___x_2404_ = 0;
v___x_2405_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_2393_, v___x_2403_, v___f_2401_, v___x_2404_, v___x_2404_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
if (lean_obj_tag(v___x_2405_) == 0)
{
lean_object* v_a_2406_; lean_object* v___x_2407_; lean_object* v___f_2408_; uint8_t v___y_2410_; uint8_t v___x_2553_; 
v_a_2406_ = lean_ctor_get(v___x_2405_, 0);
lean_inc(v_a_2406_);
lean_dec_ref_known(v___x_2405_, 1);
v___x_2407_ = lean_box(v___x_2404_);
lean_inc(v_declName_2375_);
v___f_2408_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__7___boxed), 9, 4);
lean_closure_set(v___f_2408_, 0, v_a_2406_);
lean_closure_set(v___f_2408_, 1, v_declName_2375_);
lean_closure_set(v___f_2408_, 2, v_levelParams_2392_);
lean_closure_set(v___f_2408_, 3, v___x_2407_);
v___x_2553_ = l_Lean_isPrivateName(v_declName_2375_);
if (v___x_2553_ == 0)
{
uint8_t v___x_2554_; 
v___x_2554_ = 1;
v___y_2410_ = v___x_2554_;
goto v___jp_2409_;
}
else
{
v___y_2410_ = v___x_2404_;
goto v___jp_2409_;
}
v___jp_2409_:
{
lean_object* v___x_2411_; 
v___x_2411_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v___f_2408_, v___y_2410_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
if (lean_obj_tag(v___x_2411_) == 0)
{
lean_object* v___x_2412_; lean_object* v_env_2413_; lean_object* v_nextMacroScope_2414_; lean_object* v_ngen_2415_; lean_object* v_auxDeclNGen_2416_; lean_object* v_traceState_2417_; lean_object* v_recordedDeps_2418_; lean_object* v_messages_2419_; lean_object* v_infoState_2420_; lean_object* v_snapshotTasks_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2551_; 
lean_dec_ref_known(v___x_2411_, 1);
v___x_2412_ = lean_st_ref_take(v_a_2380_);
v_env_2413_ = lean_ctor_get(v___x_2412_, 0);
v_nextMacroScope_2414_ = lean_ctor_get(v___x_2412_, 1);
v_ngen_2415_ = lean_ctor_get(v___x_2412_, 2);
v_auxDeclNGen_2416_ = lean_ctor_get(v___x_2412_, 3);
v_traceState_2417_ = lean_ctor_get(v___x_2412_, 4);
v_recordedDeps_2418_ = lean_ctor_get(v___x_2412_, 6);
v_messages_2419_ = lean_ctor_get(v___x_2412_, 7);
v_infoState_2420_ = lean_ctor_get(v___x_2412_, 8);
v_snapshotTasks_2421_ = lean_ctor_get(v___x_2412_, 9);
v_isSharedCheck_2551_ = !lean_is_exclusive(v___x_2412_);
if (v_isSharedCheck_2551_ == 0)
{
lean_object* v_unused_2552_; 
v_unused_2552_ = lean_ctor_get(v___x_2412_, 5);
lean_dec(v_unused_2552_);
v___x_2423_ = v___x_2412_;
v_isShared_2424_ = v_isSharedCheck_2551_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_snapshotTasks_2421_);
lean_inc(v_infoState_2420_);
lean_inc(v_messages_2419_);
lean_inc(v_recordedDeps_2418_);
lean_inc(v_traceState_2417_);
lean_inc(v_auxDeclNGen_2416_);
lean_inc(v_ngen_2415_);
lean_inc(v_nextMacroScope_2414_);
lean_inc(v_env_2413_);
lean_dec(v___x_2412_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2551_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2428_; 
lean_inc(v_declName_2375_);
v___x_2425_ = l_Lean_Meta_markMatcherLike(v_env_2413_, v_declName_2375_);
v___x_2426_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 5, v___x_2426_);
lean_ctor_set(v___x_2423_, 0, v___x_2425_);
v___x_2428_ = v___x_2423_;
goto v_reusejp_2427_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v___x_2425_);
lean_ctor_set(v_reuseFailAlloc_2550_, 1, v_nextMacroScope_2414_);
lean_ctor_set(v_reuseFailAlloc_2550_, 2, v_ngen_2415_);
lean_ctor_set(v_reuseFailAlloc_2550_, 3, v_auxDeclNGen_2416_);
lean_ctor_set(v_reuseFailAlloc_2550_, 4, v_traceState_2417_);
lean_ctor_set(v_reuseFailAlloc_2550_, 5, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2550_, 6, v_recordedDeps_2418_);
lean_ctor_set(v_reuseFailAlloc_2550_, 7, v_messages_2419_);
lean_ctor_set(v_reuseFailAlloc_2550_, 8, v_infoState_2420_);
lean_ctor_set(v_reuseFailAlloc_2550_, 9, v_snapshotTasks_2421_);
v___x_2428_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2427_;
}
v_reusejp_2427_:
{
lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v_mctx_2431_; lean_object* v_zetaDeltaFVarIds_2432_; lean_object* v_postponed_2433_; lean_object* v_diag_2434_; lean_object* v___x_2436_; uint8_t v_isShared_2437_; uint8_t v_isSharedCheck_2548_; 
v___x_2429_ = lean_st_ref_put(v_a_2380_, v___x_2428_);
v___x_2430_ = lean_st_ref_take(v_a_2378_);
v_mctx_2431_ = lean_ctor_get(v___x_2430_, 0);
v_zetaDeltaFVarIds_2432_ = lean_ctor_get(v___x_2430_, 2);
v_postponed_2433_ = lean_ctor_get(v___x_2430_, 3);
v_diag_2434_ = lean_ctor_get(v___x_2430_, 4);
v_isSharedCheck_2548_ = !lean_is_exclusive(v___x_2430_);
if (v_isSharedCheck_2548_ == 0)
{
lean_object* v_unused_2549_; 
v_unused_2549_ = lean_ctor_get(v___x_2430_, 1);
lean_dec(v_unused_2549_);
v___x_2436_ = v___x_2430_;
v_isShared_2437_ = v_isSharedCheck_2548_;
goto v_resetjp_2435_;
}
else
{
lean_inc(v_diag_2434_);
lean_inc(v_postponed_2433_);
lean_inc(v_zetaDeltaFVarIds_2432_);
lean_inc(v_mctx_2431_);
lean_dec(v___x_2430_);
v___x_2436_ = lean_box(0);
v_isShared_2437_ = v_isSharedCheck_2548_;
goto v_resetjp_2435_;
}
v_resetjp_2435_:
{
lean_object* v___x_2438_; lean_object* v___x_2440_; 
v___x_2438_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_2437_ == 0)
{
lean_ctor_set(v___x_2436_, 1, v___x_2438_);
v___x_2440_ = v___x_2436_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v_mctx_2431_);
lean_ctor_set(v_reuseFailAlloc_2547_, 1, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2547_, 2, v_zetaDeltaFVarIds_2432_);
lean_ctor_set(v_reuseFailAlloc_2547_, 3, v_postponed_2433_);
lean_ctor_set(v_reuseFailAlloc_2547_, 4, v_diag_2434_);
v___x_2440_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v_env_2443_; lean_object* v_nextMacroScope_2444_; lean_object* v_ngen_2445_; lean_object* v_auxDeclNGen_2446_; lean_object* v_traceState_2447_; lean_object* v_recordedDeps_2448_; lean_object* v_messages_2449_; lean_object* v_infoState_2450_; lean_object* v_snapshotTasks_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2545_; 
v___x_2441_ = lean_st_ref_put(v_a_2378_, v___x_2440_);
v___x_2442_ = lean_st_ref_take(v_a_2380_);
v_env_2443_ = lean_ctor_get(v___x_2442_, 0);
v_nextMacroScope_2444_ = lean_ctor_get(v___x_2442_, 1);
v_ngen_2445_ = lean_ctor_get(v___x_2442_, 2);
v_auxDeclNGen_2446_ = lean_ctor_get(v___x_2442_, 3);
v_traceState_2447_ = lean_ctor_get(v___x_2442_, 4);
v_recordedDeps_2448_ = lean_ctor_get(v___x_2442_, 6);
v_messages_2449_ = lean_ctor_get(v___x_2442_, 7);
v_infoState_2450_ = lean_ctor_get(v___x_2442_, 8);
v_snapshotTasks_2451_ = lean_ctor_get(v___x_2442_, 9);
v_isSharedCheck_2545_ = !lean_is_exclusive(v___x_2442_);
if (v_isSharedCheck_2545_ == 0)
{
lean_object* v_unused_2546_; 
v_unused_2546_ = lean_ctor_get(v___x_2442_, 5);
lean_dec(v_unused_2546_);
v___x_2453_ = v___x_2442_;
v_isShared_2454_ = v_isSharedCheck_2545_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_snapshotTasks_2451_);
lean_inc(v_infoState_2450_);
lean_inc(v_messages_2449_);
lean_inc(v_recordedDeps_2448_);
lean_inc(v_traceState_2447_);
lean_inc(v_auxDeclNGen_2446_);
lean_inc(v_ngen_2445_);
lean_inc(v_nextMacroScope_2444_);
lean_inc(v_env_2443_);
lean_dec(v___x_2442_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2545_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v___x_2455_; lean_object* v___x_2457_; 
lean_inc(v_declName_2375_);
v___x_2455_ = l_Lean_markAuxRecursor(v_env_2443_, v_declName_2375_);
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 5, v___x_2426_);
lean_ctor_set(v___x_2453_, 0, v___x_2455_);
v___x_2457_ = v___x_2453_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v___x_2455_);
lean_ctor_set(v_reuseFailAlloc_2544_, 1, v_nextMacroScope_2444_);
lean_ctor_set(v_reuseFailAlloc_2544_, 2, v_ngen_2445_);
lean_ctor_set(v_reuseFailAlloc_2544_, 3, v_auxDeclNGen_2446_);
lean_ctor_set(v_reuseFailAlloc_2544_, 4, v_traceState_2447_);
lean_ctor_set(v_reuseFailAlloc_2544_, 5, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2544_, 6, v_recordedDeps_2448_);
lean_ctor_set(v_reuseFailAlloc_2544_, 7, v_messages_2449_);
lean_ctor_set(v_reuseFailAlloc_2544_, 8, v_infoState_2450_);
lean_ctor_set(v_reuseFailAlloc_2544_, 9, v_snapshotTasks_2451_);
v___x_2457_ = v_reuseFailAlloc_2544_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v_mctx_2460_; lean_object* v_zetaDeltaFVarIds_2461_; lean_object* v_postponed_2462_; lean_object* v_diag_2463_; lean_object* v___x_2465_; uint8_t v_isShared_2466_; uint8_t v_isSharedCheck_2542_; 
v___x_2458_ = lean_st_ref_put(v_a_2380_, v___x_2457_);
v___x_2459_ = lean_st_ref_take(v_a_2378_);
v_mctx_2460_ = lean_ctor_get(v___x_2459_, 0);
v_zetaDeltaFVarIds_2461_ = lean_ctor_get(v___x_2459_, 2);
v_postponed_2462_ = lean_ctor_get(v___x_2459_, 3);
v_diag_2463_ = lean_ctor_get(v___x_2459_, 4);
v_isSharedCheck_2542_ = !lean_is_exclusive(v___x_2459_);
if (v_isSharedCheck_2542_ == 0)
{
lean_object* v_unused_2543_; 
v_unused_2543_ = lean_ctor_get(v___x_2459_, 1);
lean_dec(v_unused_2543_);
v___x_2465_ = v___x_2459_;
v_isShared_2466_ = v_isSharedCheck_2542_;
goto v_resetjp_2464_;
}
else
{
lean_inc(v_diag_2463_);
lean_inc(v_postponed_2462_);
lean_inc(v_zetaDeltaFVarIds_2461_);
lean_inc(v_mctx_2460_);
lean_dec(v___x_2459_);
v___x_2465_ = lean_box(0);
v_isShared_2466_ = v_isSharedCheck_2542_;
goto v_resetjp_2464_;
}
v_resetjp_2464_:
{
lean_object* v___x_2468_; 
if (v_isShared_2466_ == 0)
{
lean_ctor_set(v___x_2465_, 1, v___x_2438_);
v___x_2468_ = v___x_2465_;
goto v_reusejp_2467_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v_mctx_2460_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2541_, 2, v_zetaDeltaFVarIds_2461_);
lean_ctor_set(v_reuseFailAlloc_2541_, 3, v_postponed_2462_);
lean_ctor_set(v_reuseFailAlloc_2541_, 4, v_diag_2463_);
v___x_2468_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2467_;
}
v_reusejp_2467_:
{
lean_object* v___x_2469_; lean_object* v___x_2470_; lean_object* v_env_2471_; lean_object* v_nextMacroScope_2472_; lean_object* v_ngen_2473_; lean_object* v_auxDeclNGen_2474_; lean_object* v_traceState_2475_; lean_object* v_recordedDeps_2476_; lean_object* v_messages_2477_; lean_object* v_infoState_2478_; lean_object* v_snapshotTasks_2479_; lean_object* v___x_2481_; uint8_t v_isShared_2482_; uint8_t v_isSharedCheck_2539_; 
v___x_2469_ = lean_st_ref_put(v_a_2378_, v___x_2468_);
v___x_2470_ = lean_st_ref_take(v_a_2380_);
v_env_2471_ = lean_ctor_get(v___x_2470_, 0);
v_nextMacroScope_2472_ = lean_ctor_get(v___x_2470_, 1);
v_ngen_2473_ = lean_ctor_get(v___x_2470_, 2);
v_auxDeclNGen_2474_ = lean_ctor_get(v___x_2470_, 3);
v_traceState_2475_ = lean_ctor_get(v___x_2470_, 4);
v_recordedDeps_2476_ = lean_ctor_get(v___x_2470_, 6);
v_messages_2477_ = lean_ctor_get(v___x_2470_, 7);
v_infoState_2478_ = lean_ctor_get(v___x_2470_, 8);
v_snapshotTasks_2479_ = lean_ctor_get(v___x_2470_, 9);
v_isSharedCheck_2539_ = !lean_is_exclusive(v___x_2470_);
if (v_isSharedCheck_2539_ == 0)
{
lean_object* v_unused_2540_; 
v_unused_2540_ = lean_ctor_get(v___x_2470_, 5);
lean_dec(v_unused_2540_);
v___x_2481_ = v___x_2470_;
v_isShared_2482_ = v_isSharedCheck_2539_;
goto v_resetjp_2480_;
}
else
{
lean_inc(v_snapshotTasks_2479_);
lean_inc(v_infoState_2478_);
lean_inc(v_messages_2477_);
lean_inc(v_recordedDeps_2476_);
lean_inc(v_traceState_2475_);
lean_inc(v_auxDeclNGen_2474_);
lean_inc(v_ngen_2473_);
lean_inc(v_nextMacroScope_2472_);
lean_inc(v_env_2471_);
lean_dec(v___x_2470_);
v___x_2481_ = lean_box(0);
v_isShared_2482_ = v_isSharedCheck_2539_;
goto v_resetjp_2480_;
}
v_resetjp_2480_:
{
lean_object* v___x_2483_; lean_object* v___x_2485_; 
lean_inc(v_declName_2375_);
v___x_2483_ = l_Lean_Meta_addToCompletionBlackList(v_env_2471_, v_declName_2375_);
if (v_isShared_2482_ == 0)
{
lean_ctor_set(v___x_2481_, 5, v___x_2426_);
lean_ctor_set(v___x_2481_, 0, v___x_2483_);
v___x_2485_ = v___x_2481_;
goto v_reusejp_2484_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v___x_2483_);
lean_ctor_set(v_reuseFailAlloc_2538_, 1, v_nextMacroScope_2472_);
lean_ctor_set(v_reuseFailAlloc_2538_, 2, v_ngen_2473_);
lean_ctor_set(v_reuseFailAlloc_2538_, 3, v_auxDeclNGen_2474_);
lean_ctor_set(v_reuseFailAlloc_2538_, 4, v_traceState_2475_);
lean_ctor_set(v_reuseFailAlloc_2538_, 5, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2538_, 6, v_recordedDeps_2476_);
lean_ctor_set(v_reuseFailAlloc_2538_, 7, v_messages_2477_);
lean_ctor_set(v_reuseFailAlloc_2538_, 8, v_infoState_2478_);
lean_ctor_set(v_reuseFailAlloc_2538_, 9, v_snapshotTasks_2479_);
v___x_2485_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2484_;
}
v_reusejp_2484_:
{
lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v_mctx_2488_; lean_object* v_zetaDeltaFVarIds_2489_; lean_object* v_postponed_2490_; lean_object* v_diag_2491_; lean_object* v___x_2493_; uint8_t v_isShared_2494_; uint8_t v_isSharedCheck_2536_; 
v___x_2486_ = lean_st_ref_put(v_a_2380_, v___x_2485_);
v___x_2487_ = lean_st_ref_take(v_a_2378_);
v_mctx_2488_ = lean_ctor_get(v___x_2487_, 0);
v_zetaDeltaFVarIds_2489_ = lean_ctor_get(v___x_2487_, 2);
v_postponed_2490_ = lean_ctor_get(v___x_2487_, 3);
v_diag_2491_ = lean_ctor_get(v___x_2487_, 4);
v_isSharedCheck_2536_ = !lean_is_exclusive(v___x_2487_);
if (v_isSharedCheck_2536_ == 0)
{
lean_object* v_unused_2537_; 
v_unused_2537_ = lean_ctor_get(v___x_2487_, 1);
lean_dec(v_unused_2537_);
v___x_2493_ = v___x_2487_;
v_isShared_2494_ = v_isSharedCheck_2536_;
goto v_resetjp_2492_;
}
else
{
lean_inc(v_diag_2491_);
lean_inc(v_postponed_2490_);
lean_inc(v_zetaDeltaFVarIds_2489_);
lean_inc(v_mctx_2488_);
lean_dec(v___x_2487_);
v___x_2493_ = lean_box(0);
v_isShared_2494_ = v_isSharedCheck_2536_;
goto v_resetjp_2492_;
}
v_resetjp_2492_:
{
lean_object* v___x_2496_; 
if (v_isShared_2494_ == 0)
{
lean_ctor_set(v___x_2493_, 1, v___x_2438_);
v___x_2496_ = v___x_2493_;
goto v_reusejp_2495_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_mctx_2488_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2535_, 2, v_zetaDeltaFVarIds_2489_);
lean_ctor_set(v_reuseFailAlloc_2535_, 3, v_postponed_2490_);
lean_ctor_set(v_reuseFailAlloc_2535_, 4, v_diag_2491_);
v___x_2496_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2495_;
}
v_reusejp_2495_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v_env_2499_; lean_object* v_nextMacroScope_2500_; lean_object* v_ngen_2501_; lean_object* v_auxDeclNGen_2502_; lean_object* v_traceState_2503_; lean_object* v_recordedDeps_2504_; lean_object* v_messages_2505_; lean_object* v_infoState_2506_; lean_object* v_snapshotTasks_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2533_; 
v___x_2497_ = lean_st_ref_put(v_a_2378_, v___x_2496_);
v___x_2498_ = lean_st_ref_take(v_a_2380_);
v_env_2499_ = lean_ctor_get(v___x_2498_, 0);
v_nextMacroScope_2500_ = lean_ctor_get(v___x_2498_, 1);
v_ngen_2501_ = lean_ctor_get(v___x_2498_, 2);
v_auxDeclNGen_2502_ = lean_ctor_get(v___x_2498_, 3);
v_traceState_2503_ = lean_ctor_get(v___x_2498_, 4);
v_recordedDeps_2504_ = lean_ctor_get(v___x_2498_, 6);
v_messages_2505_ = lean_ctor_get(v___x_2498_, 7);
v_infoState_2506_ = lean_ctor_get(v___x_2498_, 8);
v_snapshotTasks_2507_ = lean_ctor_get(v___x_2498_, 9);
v_isSharedCheck_2533_ = !lean_is_exclusive(v___x_2498_);
if (v_isSharedCheck_2533_ == 0)
{
lean_object* v_unused_2534_; 
v_unused_2534_ = lean_ctor_get(v___x_2498_, 5);
lean_dec(v_unused_2534_);
v___x_2509_ = v___x_2498_;
v_isShared_2510_ = v_isSharedCheck_2533_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_snapshotTasks_2507_);
lean_inc(v_infoState_2506_);
lean_inc(v_messages_2505_);
lean_inc(v_recordedDeps_2504_);
lean_inc(v_traceState_2503_);
lean_inc(v_auxDeclNGen_2502_);
lean_inc(v_ngen_2501_);
lean_inc(v_nextMacroScope_2500_);
lean_inc(v_env_2499_);
lean_dec(v___x_2498_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2533_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v___x_2511_; lean_object* v___x_2513_; 
lean_inc(v_declName_2375_);
v___x_2511_ = l_Lean_addProtected(v_env_2499_, v_declName_2375_);
if (v_isShared_2510_ == 0)
{
lean_ctor_set(v___x_2509_, 5, v___x_2426_);
lean_ctor_set(v___x_2509_, 0, v___x_2511_);
v___x_2513_ = v___x_2509_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v___x_2511_);
lean_ctor_set(v_reuseFailAlloc_2532_, 1, v_nextMacroScope_2500_);
lean_ctor_set(v_reuseFailAlloc_2532_, 2, v_ngen_2501_);
lean_ctor_set(v_reuseFailAlloc_2532_, 3, v_auxDeclNGen_2502_);
lean_ctor_set(v_reuseFailAlloc_2532_, 4, v_traceState_2503_);
lean_ctor_set(v_reuseFailAlloc_2532_, 5, v___x_2426_);
lean_ctor_set(v_reuseFailAlloc_2532_, 6, v_recordedDeps_2504_);
lean_ctor_set(v_reuseFailAlloc_2532_, 7, v_messages_2505_);
lean_ctor_set(v_reuseFailAlloc_2532_, 8, v_infoState_2506_);
lean_ctor_set(v_reuseFailAlloc_2532_, 9, v_snapshotTasks_2507_);
v___x_2513_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v_mctx_2516_; lean_object* v_zetaDeltaFVarIds_2517_; lean_object* v_postponed_2518_; lean_object* v_diag_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2530_; 
v___x_2514_ = lean_st_ref_put(v_a_2380_, v___x_2513_);
v___x_2515_ = lean_st_ref_take(v_a_2378_);
v_mctx_2516_ = lean_ctor_get(v___x_2515_, 0);
v_zetaDeltaFVarIds_2517_ = lean_ctor_get(v___x_2515_, 2);
v_postponed_2518_ = lean_ctor_get(v___x_2515_, 3);
v_diag_2519_ = lean_ctor_get(v___x_2515_, 4);
v_isSharedCheck_2530_ = !lean_is_exclusive(v___x_2515_);
if (v_isSharedCheck_2530_ == 0)
{
lean_object* v_unused_2531_; 
v_unused_2531_ = lean_ctor_get(v___x_2515_, 1);
lean_dec(v_unused_2531_);
v___x_2521_ = v___x_2515_;
v_isShared_2522_ = v_isSharedCheck_2530_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_diag_2519_);
lean_inc(v_postponed_2518_);
lean_inc(v_zetaDeltaFVarIds_2517_);
lean_inc(v_mctx_2516_);
lean_dec(v___x_2515_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2530_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
lean_object* v___x_2524_; 
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 1, v___x_2438_);
v___x_2524_ = v___x_2521_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v_mctx_2516_);
lean_ctor_set(v_reuseFailAlloc_2529_, 1, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2529_, 2, v_zetaDeltaFVarIds_2517_);
lean_ctor_set(v_reuseFailAlloc_2529_, 3, v_postponed_2518_);
lean_ctor_set(v_reuseFailAlloc_2529_, 4, v_diag_2519_);
v___x_2524_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; 
v___x_2525_ = lean_st_ref_put(v_a_2378_, v___x_2524_);
v___x_2526_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v_declName_2375_);
v___x_2527_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v___x_2526_, v_declName_2375_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
if (lean_obj_tag(v___x_2527_) == 0)
{
lean_object* v___x_2528_; 
lean_dec_ref_known(v___x_2527_, 1);
v___x_2528_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(v_declName_2375_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
return v___x_2528_;
}
else
{
lean_dec(v_declName_2375_);
return v___x_2527_;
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
lean_dec(v_declName_2375_);
return v___x_2411_;
}
}
}
else
{
lean_object* v_a_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2562_; 
lean_dec(v_levelParams_2392_);
lean_dec(v_declName_2375_);
v_a_2555_ = lean_ctor_get(v___x_2405_, 0);
v_isSharedCheck_2562_ = !lean_is_exclusive(v___x_2405_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2557_ = v___x_2405_;
v_isShared_2558_ = v_isSharedCheck_2562_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_a_2555_);
lean_dec(v___x_2405_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2562_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
lean_object* v___x_2560_; 
if (v_isShared_2558_ == 0)
{
v___x_2560_ = v___x_2557_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v_a_2555_);
v___x_2560_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
return v___x_2560_;
}
}
}
}
}
else
{
lean_object* v___x_2564_; lean_object* v___x_2565_; 
lean_dec(v___x_2395_);
lean_dec_ref(v_type_2393_);
lean_dec(v_levelParams_2392_);
lean_dec(v_name_2391_);
lean_dec(v___x_2388_);
lean_del_object(v___x_2386_);
lean_dec_ref(v_val_2384_);
lean_dec(v_indName_2376_);
lean_dec(v_declName_2375_);
v___x_2564_ = lean_obj_once(&l_Lean_mkCasesOnSameCtorHet___closed__3, &l_Lean_mkCasesOnSameCtorHet___closed__3_once, _init_l_Lean_mkCasesOnSameCtorHet___closed__3);
v___x_2565_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_2564_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
return v___x_2565_;
}
}
else
{
lean_object* v_a_2566_; lean_object* v___x_2568_; uint8_t v_isShared_2569_; uint8_t v_isSharedCheck_2573_; 
lean_dec(v___x_2388_);
lean_del_object(v___x_2386_);
lean_dec_ref(v_val_2384_);
lean_dec(v_indName_2376_);
lean_dec(v_declName_2375_);
v_a_2566_ = lean_ctor_get(v___x_2389_, 0);
v_isSharedCheck_2573_ = !lean_is_exclusive(v___x_2389_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2568_ = v___x_2389_;
v_isShared_2569_ = v_isSharedCheck_2573_;
goto v_resetjp_2567_;
}
else
{
lean_inc(v_a_2566_);
lean_dec(v___x_2389_);
v___x_2568_ = lean_box(0);
v_isShared_2569_ = v_isSharedCheck_2573_;
goto v_resetjp_2567_;
}
v_resetjp_2567_:
{
lean_object* v___x_2571_; 
if (v_isShared_2569_ == 0)
{
v___x_2571_ = v___x_2568_;
goto v_reusejp_2570_;
}
else
{
lean_object* v_reuseFailAlloc_2572_; 
v_reuseFailAlloc_2572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2572_, 0, v_a_2566_);
v___x_2571_ = v_reuseFailAlloc_2572_;
goto v_reusejp_2570_;
}
v_reusejp_2570_:
{
return v___x_2571_;
}
}
}
}
}
else
{
lean_object* v___x_2575_; lean_object* v___x_2576_; 
lean_dec(v_a_2383_);
lean_dec(v_indName_2376_);
lean_dec(v_declName_2375_);
v___x_2575_ = lean_obj_once(&l_Lean_mkCasesOnSameCtorHet___closed__5, &l_Lean_mkCasesOnSameCtorHet___closed__5_once, _init_l_Lean_mkCasesOnSameCtorHet___closed__5);
v___x_2576_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_2575_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_);
return v___x_2576_;
}
}
else
{
lean_object* v_a_2577_; lean_object* v___x_2579_; uint8_t v_isShared_2580_; uint8_t v_isSharedCheck_2584_; 
lean_dec(v_indName_2376_);
lean_dec(v_declName_2375_);
v_a_2577_ = lean_ctor_get(v___x_2382_, 0);
v_isSharedCheck_2584_ = !lean_is_exclusive(v___x_2382_);
if (v_isSharedCheck_2584_ == 0)
{
v___x_2579_ = v___x_2382_;
v_isShared_2580_ = v_isSharedCheck_2584_;
goto v_resetjp_2578_;
}
else
{
lean_inc(v_a_2577_);
lean_dec(v___x_2382_);
v___x_2579_ = lean_box(0);
v_isShared_2580_ = v_isSharedCheck_2584_;
goto v_resetjp_2578_;
}
v_resetjp_2578_:
{
lean_object* v___x_2582_; 
if (v_isShared_2580_ == 0)
{
v___x_2582_ = v___x_2579_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v_a_2577_);
v___x_2582_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
return v___x_2582_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___boxed(lean_object* v_declName_2585_, lean_object* v_indName_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_){
_start:
{
lean_object* v_res_2592_; 
v_res_2592_ = l_Lean_mkCasesOnSameCtorHet(v_declName_2585_, v_indName_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_);
lean_dec(v_a_2590_);
lean_dec_ref(v_a_2589_);
lean_dec(v_a_2588_);
lean_dec_ref(v_a_2587_);
return v_res_2592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4(lean_object* v_00_u03b1_2593_, lean_object* v_name_2594_, lean_object* v_type_2595_, lean_object* v_k_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_){
_start:
{
lean_object* v___x_2602_; 
v___x_2602_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_name_2594_, v_type_2595_, v_k_2596_, v___y_2597_, v___y_2598_, v___y_2599_, v___y_2600_);
return v___x_2602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___boxed(lean_object* v_00_u03b1_2603_, lean_object* v_name_2604_, lean_object* v_type_2605_, lean_object* v_k_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_){
_start:
{
lean_object* v_res_2612_; 
v_res_2612_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4(v_00_u03b1_2603_, v_name_2604_, v_type_2605_, v_k_2606_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_);
lean_dec(v___y_2610_);
lean_dec_ref(v___y_2609_);
lean_dec(v___y_2608_);
lean_dec_ref(v___y_2607_);
return v_res_2612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5(lean_object* v_tail_2613_, lean_object* v_params_2614_, lean_object* v_alts_2615_, lean_object* v___x_2616_, lean_object* v_ism2_2617_, lean_object* v_motive_2618_, lean_object* v_val_2619_, lean_object* v_indName_2620_, lean_object* v___x_2621_, lean_object* v___x_2622_, lean_object* v___x_2623_, lean_object* v_as_2624_, size_t v_sz_2625_, size_t v_i_2626_, lean_object* v_bs_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_){
_start:
{
lean_object* v___x_2633_; 
v___x_2633_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_tail_2613_, v_params_2614_, v_alts_2615_, v___x_2616_, v_ism2_2617_, v_motive_2618_, v_val_2619_, v_indName_2620_, v___x_2621_, v___x_2622_, v___x_2623_, v_sz_2625_, v_i_2626_, v_bs_2627_, v___y_2628_, v___y_2629_, v___y_2630_, v___y_2631_);
return v___x_2633_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___boxed(lean_object** _args){
lean_object* v_tail_2634_ = _args[0];
lean_object* v_params_2635_ = _args[1];
lean_object* v_alts_2636_ = _args[2];
lean_object* v___x_2637_ = _args[3];
lean_object* v_ism2_2638_ = _args[4];
lean_object* v_motive_2639_ = _args[5];
lean_object* v_val_2640_ = _args[6];
lean_object* v_indName_2641_ = _args[7];
lean_object* v___x_2642_ = _args[8];
lean_object* v___x_2643_ = _args[9];
lean_object* v___x_2644_ = _args[10];
lean_object* v_as_2645_ = _args[11];
lean_object* v_sz_2646_ = _args[12];
lean_object* v_i_2647_ = _args[13];
lean_object* v_bs_2648_ = _args[14];
lean_object* v___y_2649_ = _args[15];
lean_object* v___y_2650_ = _args[16];
lean_object* v___y_2651_ = _args[17];
lean_object* v___y_2652_ = _args[18];
lean_object* v___y_2653_ = _args[19];
_start:
{
size_t v_sz_boxed_2654_; size_t v_i_boxed_2655_; lean_object* v_res_2656_; 
v_sz_boxed_2654_ = lean_unbox_usize(v_sz_2646_);
lean_dec(v_sz_2646_);
v_i_boxed_2655_ = lean_unbox_usize(v_i_2647_);
lean_dec(v_i_2647_);
v_res_2656_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5(v_tail_2634_, v_params_2635_, v_alts_2636_, v___x_2637_, v_ism2_2638_, v_motive_2639_, v_val_2640_, v_indName_2641_, v___x_2642_, v___x_2643_, v___x_2644_, v_as_2645_, v_sz_boxed_2654_, v_i_boxed_2655_, v_bs_2648_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_);
lean_dec(v___y_2652_);
lean_dec_ref(v___y_2651_);
lean_dec(v___y_2650_);
lean_dec_ref(v___y_2649_);
lean_dec_ref(v_as_2645_);
return v_res_2656_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(lean_object* v_tail_2657_, lean_object* v_params_2658_, lean_object* v___x_2659_, lean_object* v_motive_2660_, lean_object* v_as_2661_, size_t v_sz_2662_, size_t v_i_2663_, lean_object* v_bs_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_){
_start:
{
lean_object* v___x_2670_; 
v___x_2670_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_2657_, v_params_2658_, v___x_2659_, v_motive_2660_, v_sz_2662_, v_i_2663_, v_bs_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_);
return v___x_2670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___boxed(lean_object* v_tail_2671_, lean_object* v_params_2672_, lean_object* v___x_2673_, lean_object* v_motive_2674_, lean_object* v_as_2675_, lean_object* v_sz_2676_, lean_object* v_i_2677_, lean_object* v_bs_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_){
_start:
{
size_t v_sz_boxed_2684_; size_t v_i_boxed_2685_; lean_object* v_res_2686_; 
v_sz_boxed_2684_ = lean_unbox_usize(v_sz_2676_);
lean_dec(v_sz_2676_);
v_i_boxed_2685_ = lean_unbox_usize(v_i_2677_);
lean_dec(v_i_2677_);
v_res_2686_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(v_tail_2671_, v_params_2672_, v___x_2673_, v_motive_2674_, v_as_2675_, v_sz_boxed_2684_, v_i_boxed_2685_, v_bs_2678_, v___y_2679_, v___y_2680_, v___y_2681_, v___y_2682_);
lean_dec(v___y_2682_);
lean_dec_ref(v___y_2681_);
lean_dec(v___y_2680_);
lean_dec_ref(v___y_2679_);
lean_dec_ref(v_as_2675_);
lean_dec_ref(v_params_2672_);
return v_res_2686_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11(lean_object* v_00_u03b1_2687_, lean_object* v_x_2688_, uint8_t v_isExporting_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_){
_start:
{
lean_object* v___x_2695_; 
v___x_2695_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_x_2688_, v_isExporting_2689_, v___y_2690_, v___y_2691_, v___y_2692_, v___y_2693_);
return v___x_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___boxed(lean_object* v_00_u03b1_2696_, lean_object* v_x_2697_, lean_object* v_isExporting_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_){
_start:
{
uint8_t v_isExporting_boxed_2704_; lean_object* v_res_2705_; 
v_isExporting_boxed_2704_ = lean_unbox(v_isExporting_2698_);
v_res_2705_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11(v_00_u03b1_2696_, v_x_2697_, v_isExporting_boxed_2704_, v___y_2699_, v___y_2700_, v___y_2701_, v___y_2702_);
lean_dec(v___y_2702_);
lean_dec_ref(v___y_2701_);
lean_dec(v___y_2700_);
lean_dec_ref(v___y_2699_);
return v_res_2705_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12_spec__15(lean_object* v_00_u03b2_2706_){
_start:
{
lean_object* v___x_2707_; 
v___x_2707_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(){
_start:
{
lean_object* v___x_2709_; 
v___x_2709_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2709_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___boxed(lean_object* v___dummy_2710_){
_start:
{
lean_object* v_res_2711_; 
v_res_2711_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg();
return v_res_2711_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__12(lean_object* v_00_u03b2_2712_){
_start:
{
lean_object* v___x_2713_; 
v___x_2713_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__2);
return v___x_2713_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(lean_object* v_00_u03b1_2714_, lean_object* v_constName_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_, lean_object* v___y_2719_){
_start:
{
lean_object* v___x_2721_; 
v___x_2721_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_2715_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
return v___x_2721_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2722_, lean_object* v_constName_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_){
_start:
{
lean_object* v_res_2729_; 
v_res_2729_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(v_00_u03b1_2722_, v_constName_2723_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_);
lean_dec(v___y_2727_);
lean_dec_ref(v___y_2726_);
lean_dec(v___y_2725_);
lean_dec_ref(v___y_2724_);
return v_res_2729_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(lean_object* v_00_u03b1_2730_, lean_object* v_attrName_2731_, lean_object* v_declName_2732_, lean_object* v_asyncPrefix_x3f_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_){
_start:
{
lean_object* v___x_2739_; 
v___x_2739_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_attrName_2731_, v_declName_2732_, v_asyncPrefix_x3f_2733_, v___y_2734_, v___y_2735_, v___y_2736_, v___y_2737_);
return v___x_2739_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___boxed(lean_object* v_00_u03b1_2740_, lean_object* v_attrName_2741_, lean_object* v_declName_2742_, lean_object* v_asyncPrefix_x3f_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_){
_start:
{
lean_object* v_res_2749_; 
v_res_2749_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(v_00_u03b1_2740_, v_attrName_2741_, v_declName_2742_, v_asyncPrefix_x3f_2743_, v___y_2744_, v___y_2745_, v___y_2746_, v___y_2747_);
lean_dec(v___y_2747_);
lean_dec_ref(v___y_2746_);
lean_dec(v___y_2745_);
lean_dec_ref(v___y_2744_);
return v_res_2749_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(lean_object* v_00_u03b1_2750_, lean_object* v_attrName_2751_, lean_object* v_declName_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_){
_start:
{
lean_object* v___x_2758_; 
v___x_2758_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_attrName_2751_, v_declName_2752_, v___y_2753_, v___y_2754_, v___y_2755_, v___y_2756_);
return v___x_2758_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___boxed(lean_object* v_00_u03b1_2759_, lean_object* v_attrName_2760_, lean_object* v_declName_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_, lean_object* v___y_2765_, lean_object* v___y_2766_){
_start:
{
lean_object* v_res_2767_; 
v_res_2767_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(v_00_u03b1_2759_, v_attrName_2760_, v_declName_2761_, v___y_2762_, v___y_2763_, v___y_2764_, v___y_2765_);
lean_dec(v___y_2765_);
lean_dec_ref(v___y_2764_);
lean_dec(v___y_2763_);
lean_dec_ref(v___y_2762_);
return v_res_2767_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(lean_object* v_declName_2768_, uint8_t v_s_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_){
_start:
{
lean_object* v___x_2775_; 
v___x_2775_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2768_, v_s_2769_, v___y_2771_, v___y_2773_);
return v___x_2775_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___boxed(lean_object* v_declName_2776_, lean_object* v_s_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
uint8_t v_s_boxed_2783_; lean_object* v_res_2784_; 
v_s_boxed_2783_ = lean_unbox(v_s_2777_);
v_res_2784_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(v_declName_2776_, v_s_boxed_2783_, v___y_2778_, v___y_2779_, v___y_2780_, v___y_2781_);
lean_dec(v___y_2781_);
lean_dec_ref(v___y_2780_);
lean_dec(v___y_2779_);
lean_dec_ref(v___y_2778_);
return v_res_2784_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7(lean_object* v_00_u03b1_2785_, lean_object* v_ref_2786_, lean_object* v_constName_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v___x_2793_; 
v___x_2793_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___redArg(v_ref_2786_, v_constName_2787_, v___y_2788_, v___y_2789_, v___y_2790_, v___y_2791_);
return v___x_2793_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7___boxed(lean_object* v_00_u03b1_2794_, lean_object* v_ref_2795_, lean_object* v_constName_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_){
_start:
{
lean_object* v_res_2802_; 
v_res_2802_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7(v_00_u03b1_2794_, v_ref_2795_, v_constName_2796_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_);
lean_dec(v___y_2800_);
lean_dec_ref(v___y_2799_);
lean_dec(v___y_2798_);
lean_dec_ref(v___y_2797_);
lean_dec(v_ref_2795_);
return v_res_2802_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23(lean_object* v_00_u03b1_2803_, lean_object* v_msg_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_){
_start:
{
lean_object* v___x_2810_; 
v___x_2810_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v_msg_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_);
return v___x_2810_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___boxed(lean_object* v_00_u03b1_2811_, lean_object* v_msg_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_){
_start:
{
lean_object* v_res_2818_; 
v_res_2818_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23(v_00_u03b1_2811_, v_msg_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_);
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2815_);
lean_dec(v___y_2814_);
lean_dec_ref(v___y_2813_);
return v_res_2818_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19(lean_object* v_00_u03b1_2819_, lean_object* v_ref_2820_, lean_object* v_msg_2821_, lean_object* v_declHint_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_){
_start:
{
lean_object* v___x_2828_; 
v___x_2828_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___redArg(v_ref_2820_, v_msg_2821_, v_declHint_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
return v___x_2828_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19___boxed(lean_object* v_00_u03b1_2829_, lean_object* v_ref_2830_, lean_object* v_msg_2831_, lean_object* v_declHint_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_){
_start:
{
lean_object* v_res_2838_; 
v_res_2838_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19(v_00_u03b1_2829_, v_ref_2830_, v_msg_2831_, v_declHint_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_);
lean_dec(v___y_2836_);
lean_dec_ref(v___y_2835_);
lean_dec(v___y_2834_);
lean_dec_ref(v___y_2833_);
lean_dec(v_ref_2830_);
return v_res_2838_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30(lean_object* v_msg_2839_, lean_object* v_declHint_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_){
_start:
{
lean_object* v___x_2846_; 
v___x_2846_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___redArg(v_msg_2839_, v_declHint_2840_, v___y_2844_);
return v___x_2846_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30___boxed(lean_object* v_msg_2847_, lean_object* v_declHint_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_){
_start:
{
lean_object* v_res_2854_; 
v_res_2854_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__25_spec__30(v_msg_2847_, v_declHint_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_);
lean_dec(v___y_2852_);
lean_dec_ref(v___y_2851_);
lean_dec(v___y_2850_);
lean_dec_ref(v___y_2849_);
return v_res_2854_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26(lean_object* v_00_u03b1_2855_, lean_object* v_ref_2856_, lean_object* v_msg_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_){
_start:
{
lean_object* v___x_2863_; 
v___x_2863_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___redArg(v_ref_2856_, v_msg_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_);
return v___x_2863_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26___boxed(lean_object* v_00_u03b1_2864_, lean_object* v_ref_2865_, lean_object* v_msg_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_){
_start:
{
lean_object* v_res_2872_; 
v_res_2872_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__7_spec__19_spec__26(v_00_u03b1_2864_, v_ref_2865_, v_msg_2866_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
lean_dec(v___y_2870_);
lean_dec_ref(v___y_2869_);
lean_dec(v___y_2868_);
lean_dec_ref(v___y_2867_);
lean_dec(v_ref_2865_);
return v_res_2872_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(lean_object* v_e_2873_, lean_object* v___y_2874_){
_start:
{
uint8_t v___x_2876_; 
v___x_2876_ = l_Lean_Expr_hasMVar(v_e_2873_);
if (v___x_2876_ == 0)
{
lean_object* v___x_2877_; 
v___x_2877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2877_, 0, v_e_2873_);
return v___x_2877_;
}
else
{
lean_object* v___x_2878_; lean_object* v_mctx_2879_; lean_object* v___x_2880_; lean_object* v_fst_2881_; lean_object* v_snd_2882_; lean_object* v___x_2883_; lean_object* v_cache_2884_; lean_object* v_zetaDeltaFVarIds_2885_; lean_object* v_postponed_2886_; lean_object* v_diag_2887_; lean_object* v___x_2889_; uint8_t v_isShared_2890_; uint8_t v_isSharedCheck_2896_; 
v___x_2878_ = lean_st_ref_get(v___y_2874_);
v_mctx_2879_ = lean_ctor_get(v___x_2878_, 0);
lean_inc_ref(v_mctx_2879_);
lean_dec(v___x_2878_);
v___x_2880_ = l_Lean_instantiateMVarsCore(v_mctx_2879_, v_e_2873_);
v_fst_2881_ = lean_ctor_get(v___x_2880_, 0);
lean_inc(v_fst_2881_);
v_snd_2882_ = lean_ctor_get(v___x_2880_, 1);
lean_inc(v_snd_2882_);
lean_dec_ref(v___x_2880_);
v___x_2883_ = lean_st_ref_take(v___y_2874_);
v_cache_2884_ = lean_ctor_get(v___x_2883_, 1);
v_zetaDeltaFVarIds_2885_ = lean_ctor_get(v___x_2883_, 2);
v_postponed_2886_ = lean_ctor_get(v___x_2883_, 3);
v_diag_2887_ = lean_ctor_get(v___x_2883_, 4);
v_isSharedCheck_2896_ = !lean_is_exclusive(v___x_2883_);
if (v_isSharedCheck_2896_ == 0)
{
lean_object* v_unused_2897_; 
v_unused_2897_ = lean_ctor_get(v___x_2883_, 0);
lean_dec(v_unused_2897_);
v___x_2889_ = v___x_2883_;
v_isShared_2890_ = v_isSharedCheck_2896_;
goto v_resetjp_2888_;
}
else
{
lean_inc(v_diag_2887_);
lean_inc(v_postponed_2886_);
lean_inc(v_zetaDeltaFVarIds_2885_);
lean_inc(v_cache_2884_);
lean_dec(v___x_2883_);
v___x_2889_ = lean_box(0);
v_isShared_2890_ = v_isSharedCheck_2896_;
goto v_resetjp_2888_;
}
v_resetjp_2888_:
{
lean_object* v___x_2892_; 
if (v_isShared_2890_ == 0)
{
lean_ctor_set(v___x_2889_, 0, v_snd_2882_);
v___x_2892_ = v___x_2889_;
goto v_reusejp_2891_;
}
else
{
lean_object* v_reuseFailAlloc_2895_; 
v_reuseFailAlloc_2895_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2895_, 0, v_snd_2882_);
lean_ctor_set(v_reuseFailAlloc_2895_, 1, v_cache_2884_);
lean_ctor_set(v_reuseFailAlloc_2895_, 2, v_zetaDeltaFVarIds_2885_);
lean_ctor_set(v_reuseFailAlloc_2895_, 3, v_postponed_2886_);
lean_ctor_set(v_reuseFailAlloc_2895_, 4, v_diag_2887_);
v___x_2892_ = v_reuseFailAlloc_2895_;
goto v_reusejp_2891_;
}
v_reusejp_2891_:
{
lean_object* v___x_2893_; lean_object* v___x_2894_; 
v___x_2893_ = lean_st_ref_put(v___y_2874_, v___x_2892_);
v___x_2894_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2894_, 0, v_fst_2881_);
return v___x_2894_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg___boxed(lean_object* v_e_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_){
_start:
{
lean_object* v_res_2901_; 
v_res_2901_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_e_2898_, v___y_2899_);
lean_dec(v___y_2899_);
return v_res_2901_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(lean_object* v_e_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_){
_start:
{
lean_object* v___x_2908_; 
v___x_2908_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_e_2902_, v___y_2904_);
return v___x_2908_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___boxed(lean_object* v_e_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_){
_start:
{
lean_object* v_res_2915_; 
v_res_2915_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(v_e_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_);
lean_dec(v___y_2913_);
lean_dec_ref(v___y_2912_);
lean_dec(v___y_2911_);
lean_dec_ref(v___y_2910_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0(lean_object* v_motive_2916_, lean_object* v___x_2917_, lean_object* v_newEqs1_2918_, uint8_t v___x_2919_, uint8_t v___x_2920_, uint8_t v___x_2921_, lean_object* v_ism1_x27_2922_, lean_object* v_ism2_x27_2923_, lean_object* v_newRefls1_2924_, lean_object* v_newEqs2_2925_, lean_object* v_newRefls2_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_){
_start:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; 
v___x_2932_ = l_Lean_mkAppN(v_motive_2916_, v___x_2917_);
v___x_2933_ = l_Array_append___redArg(v_newEqs1_2918_, v_newEqs2_2925_);
v___x_2934_ = l_Lean_Meta_mkForallFVars(v___x_2933_, v___x_2932_, v___x_2919_, v___x_2920_, v___x_2920_, v___x_2921_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_);
lean_dec_ref(v___x_2933_);
if (lean_obj_tag(v___x_2934_) == 0)
{
lean_object* v_a_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; 
v_a_2935_ = lean_ctor_get(v___x_2934_, 0);
lean_inc(v_a_2935_);
lean_dec_ref_known(v___x_2934_, 1);
v___x_2936_ = l_Array_append___redArg(v_ism1_x27_2922_, v_ism2_x27_2923_);
v___x_2937_ = l_Lean_Meta_mkLambdaFVars(v___x_2936_, v_a_2935_, v___x_2919_, v___x_2920_, v___x_2919_, v___x_2920_, v___x_2921_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_);
lean_dec_ref(v___x_2936_);
if (lean_obj_tag(v___x_2937_) == 0)
{
lean_object* v_a_2938_; lean_object* v___x_2940_; uint8_t v_isShared_2941_; uint8_t v_isSharedCheck_2947_; 
v_a_2938_ = lean_ctor_get(v___x_2937_, 0);
v_isSharedCheck_2947_ = !lean_is_exclusive(v___x_2937_);
if (v_isSharedCheck_2947_ == 0)
{
v___x_2940_ = v___x_2937_;
v_isShared_2941_ = v_isSharedCheck_2947_;
goto v_resetjp_2939_;
}
else
{
lean_inc(v_a_2938_);
lean_dec(v___x_2937_);
v___x_2940_ = lean_box(0);
v_isShared_2941_ = v_isSharedCheck_2947_;
goto v_resetjp_2939_;
}
v_resetjp_2939_:
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2945_; 
v___x_2942_ = l_Array_append___redArg(v_newRefls1_2924_, v_newRefls2_2926_);
v___x_2943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2943_, 0, v_a_2938_);
lean_ctor_set(v___x_2943_, 1, v___x_2942_);
if (v_isShared_2941_ == 0)
{
lean_ctor_set(v___x_2940_, 0, v___x_2943_);
v___x_2945_ = v___x_2940_;
goto v_reusejp_2944_;
}
else
{
lean_object* v_reuseFailAlloc_2946_; 
v_reuseFailAlloc_2946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2946_, 0, v___x_2943_);
v___x_2945_ = v_reuseFailAlloc_2946_;
goto v_reusejp_2944_;
}
v_reusejp_2944_:
{
return v___x_2945_;
}
}
}
else
{
lean_object* v_a_2948_; lean_object* v___x_2950_; uint8_t v_isShared_2951_; uint8_t v_isSharedCheck_2955_; 
lean_dec_ref(v_newRefls1_2924_);
v_a_2948_ = lean_ctor_get(v___x_2937_, 0);
v_isSharedCheck_2955_ = !lean_is_exclusive(v___x_2937_);
if (v_isSharedCheck_2955_ == 0)
{
v___x_2950_ = v___x_2937_;
v_isShared_2951_ = v_isSharedCheck_2955_;
goto v_resetjp_2949_;
}
else
{
lean_inc(v_a_2948_);
lean_dec(v___x_2937_);
v___x_2950_ = lean_box(0);
v_isShared_2951_ = v_isSharedCheck_2955_;
goto v_resetjp_2949_;
}
v_resetjp_2949_:
{
lean_object* v___x_2953_; 
if (v_isShared_2951_ == 0)
{
v___x_2953_ = v___x_2950_;
goto v_reusejp_2952_;
}
else
{
lean_object* v_reuseFailAlloc_2954_; 
v_reuseFailAlloc_2954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2954_, 0, v_a_2948_);
v___x_2953_ = v_reuseFailAlloc_2954_;
goto v_reusejp_2952_;
}
v_reusejp_2952_:
{
return v___x_2953_;
}
}
}
}
else
{
lean_object* v_a_2956_; lean_object* v___x_2958_; uint8_t v_isShared_2959_; uint8_t v_isSharedCheck_2963_; 
lean_dec_ref(v_newRefls1_2924_);
lean_dec_ref(v_ism1_x27_2922_);
v_a_2956_ = lean_ctor_get(v___x_2934_, 0);
v_isSharedCheck_2963_ = !lean_is_exclusive(v___x_2934_);
if (v_isSharedCheck_2963_ == 0)
{
v___x_2958_ = v___x_2934_;
v_isShared_2959_ = v_isSharedCheck_2963_;
goto v_resetjp_2957_;
}
else
{
lean_inc(v_a_2956_);
lean_dec(v___x_2934_);
v___x_2958_ = lean_box(0);
v_isShared_2959_ = v_isSharedCheck_2963_;
goto v_resetjp_2957_;
}
v_resetjp_2957_:
{
lean_object* v___x_2961_; 
if (v_isShared_2959_ == 0)
{
v___x_2961_ = v___x_2958_;
goto v_reusejp_2960_;
}
else
{
lean_object* v_reuseFailAlloc_2962_; 
v_reuseFailAlloc_2962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2962_, 0, v_a_2956_);
v___x_2961_ = v_reuseFailAlloc_2962_;
goto v_reusejp_2960_;
}
v_reusejp_2960_:
{
return v___x_2961_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0___boxed(lean_object* v_motive_2964_, lean_object* v___x_2965_, lean_object* v_newEqs1_2966_, lean_object* v___x_2967_, lean_object* v___x_2968_, lean_object* v___x_2969_, lean_object* v_ism1_x27_2970_, lean_object* v_ism2_x27_2971_, lean_object* v_newRefls1_2972_, lean_object* v_newEqs2_2973_, lean_object* v_newRefls2_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_){
_start:
{
uint8_t v___x_14802__boxed_2980_; uint8_t v___x_14803__boxed_2981_; uint8_t v___x_14804__boxed_2982_; lean_object* v_res_2983_; 
v___x_14802__boxed_2980_ = lean_unbox(v___x_2967_);
v___x_14803__boxed_2981_ = lean_unbox(v___x_2968_);
v___x_14804__boxed_2982_ = lean_unbox(v___x_2969_);
v_res_2983_ = l_Lean_mkCasesOnSameCtor___lam__0(v_motive_2964_, v___x_2965_, v_newEqs1_2966_, v___x_14802__boxed_2980_, v___x_14803__boxed_2981_, v___x_14804__boxed_2982_, v_ism1_x27_2970_, v_ism2_x27_2971_, v_newRefls1_2972_, v_newEqs2_2973_, v_newRefls2_2974_, v___y_2975_, v___y_2976_, v___y_2977_, v___y_2978_);
lean_dec(v___y_2978_);
lean_dec_ref(v___y_2977_);
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
lean_dec_ref(v_newRefls2_2974_);
lean_dec_ref(v_newEqs2_2973_);
lean_dec_ref(v_ism2_x27_2971_);
lean_dec_ref(v___x_2965_);
return v_res_2983_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1(lean_object* v_motive_2984_, lean_object* v___x_2985_, uint8_t v___x_2986_, uint8_t v___x_2987_, uint8_t v___x_2988_, lean_object* v_ism1_x27_2989_, lean_object* v_ism2_x27_2990_, lean_object* v_is_2991_, lean_object* v___x_2992_, lean_object* v_newEqs1_2993_, lean_object* v_newRefls1_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_, lean_object* v___y_2997_, lean_object* v___y_2998_){
_start:
{
lean_object* v___x_3000_; lean_object* v___x_3001_; lean_object* v___x_3002_; lean_object* v___f_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; 
v___x_3000_ = lean_box(v___x_2986_);
v___x_3001_ = lean_box(v___x_2987_);
v___x_3002_ = lean_box(v___x_2988_);
lean_inc_ref(v_ism2_x27_2990_);
v___f_3003_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__0___boxed), 16, 9);
lean_closure_set(v___f_3003_, 0, v_motive_2984_);
lean_closure_set(v___f_3003_, 1, v___x_2985_);
lean_closure_set(v___f_3003_, 2, v_newEqs1_2993_);
lean_closure_set(v___f_3003_, 3, v___x_3000_);
lean_closure_set(v___f_3003_, 4, v___x_3001_);
lean_closure_set(v___f_3003_, 5, v___x_3002_);
lean_closure_set(v___f_3003_, 6, v_ism1_x27_2989_);
lean_closure_set(v___f_3003_, 7, v_ism2_x27_2990_);
lean_closure_set(v___f_3003_, 8, v_newRefls1_2994_);
v___x_3004_ = lean_array_push(v_is_2991_, v___x_2992_);
v___x_3005_ = l_Lean_Meta_withNewEqs___redArg(v___x_3004_, v_ism2_x27_2990_, v___f_3003_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_);
return v___x_3005_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1___boxed(lean_object* v_motive_3006_, lean_object* v___x_3007_, lean_object* v___x_3008_, lean_object* v___x_3009_, lean_object* v___x_3010_, lean_object* v_ism1_x27_3011_, lean_object* v_ism2_x27_3012_, lean_object* v_is_3013_, lean_object* v___x_3014_, lean_object* v_newEqs1_3015_, lean_object* v_newRefls1_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_){
_start:
{
uint8_t v___x_14893__boxed_3022_; uint8_t v___x_14894__boxed_3023_; uint8_t v___x_14895__boxed_3024_; lean_object* v_res_3025_; 
v___x_14893__boxed_3022_ = lean_unbox(v___x_3008_);
v___x_14894__boxed_3023_ = lean_unbox(v___x_3009_);
v___x_14895__boxed_3024_ = lean_unbox(v___x_3010_);
v_res_3025_ = l_Lean_mkCasesOnSameCtor___lam__1(v_motive_3006_, v___x_3007_, v___x_14893__boxed_3022_, v___x_14894__boxed_3023_, v___x_14895__boxed_3024_, v_ism1_x27_3011_, v_ism2_x27_3012_, v_is_3013_, v___x_3014_, v_newEqs1_3015_, v_newRefls1_3016_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_);
lean_dec(v___y_3020_);
lean_dec_ref(v___y_3019_);
lean_dec(v___y_3018_);
lean_dec_ref(v___y_3017_);
return v_res_3025_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2(lean_object* v___x_3026_, uint8_t v___x_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_){
_start:
{
lean_object* v___x_3033_; 
v___x_3033_ = l_Lean_addDecl(v___x_3026_, v___x_3027_, v___y_3030_, v___y_3031_);
return v___x_3033_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2___boxed(lean_object* v___x_3034_, lean_object* v___x_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_){
_start:
{
uint8_t v___x_14935__boxed_3041_; lean_object* v_res_3042_; 
v___x_14935__boxed_3041_ = lean_unbox(v___x_3035_);
v_res_3042_ = l_Lean_mkCasesOnSameCtor___lam__2(v___x_3034_, v___x_14935__boxed_3041_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_);
lean_dec(v___y_3039_);
lean_dec_ref(v___y_3038_);
lean_dec(v___y_3037_);
lean_dec_ref(v___y_3036_);
return v_res_3042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(lean_object* v_matcherName_3043_, lean_object* v_info_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_){
_start:
{
lean_object* v___x_3048_; lean_object* v_env_3049_; lean_object* v_nextMacroScope_3050_; lean_object* v_ngen_3051_; lean_object* v_auxDeclNGen_3052_; lean_object* v_traceState_3053_; lean_object* v_recordedDeps_3054_; lean_object* v_messages_3055_; lean_object* v_infoState_3056_; lean_object* v_snapshotTasks_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3084_; 
v___x_3048_ = lean_st_ref_take(v___y_3046_);
v_env_3049_ = lean_ctor_get(v___x_3048_, 0);
v_nextMacroScope_3050_ = lean_ctor_get(v___x_3048_, 1);
v_ngen_3051_ = lean_ctor_get(v___x_3048_, 2);
v_auxDeclNGen_3052_ = lean_ctor_get(v___x_3048_, 3);
v_traceState_3053_ = lean_ctor_get(v___x_3048_, 4);
v_recordedDeps_3054_ = lean_ctor_get(v___x_3048_, 6);
v_messages_3055_ = lean_ctor_get(v___x_3048_, 7);
v_infoState_3056_ = lean_ctor_get(v___x_3048_, 8);
v_snapshotTasks_3057_ = lean_ctor_get(v___x_3048_, 9);
v_isSharedCheck_3084_ = !lean_is_exclusive(v___x_3048_);
if (v_isSharedCheck_3084_ == 0)
{
lean_object* v_unused_3085_; 
v_unused_3085_ = lean_ctor_get(v___x_3048_, 5);
lean_dec(v_unused_3085_);
v___x_3059_ = v___x_3048_;
v_isShared_3060_ = v_isSharedCheck_3084_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_snapshotTasks_3057_);
lean_inc(v_infoState_3056_);
lean_inc(v_messages_3055_);
lean_inc(v_recordedDeps_3054_);
lean_inc(v_traceState_3053_);
lean_inc(v_auxDeclNGen_3052_);
lean_inc(v_ngen_3051_);
lean_inc(v_nextMacroScope_3050_);
lean_inc(v_env_3049_);
lean_dec(v___x_3048_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3084_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3064_; 
v___x_3061_ = l_Lean_Meta_Match_Extension_addMatcherInfo(v_env_3049_, v_matcherName_3043_, v_info_3044_);
v___x_3062_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__1);
if (v_isShared_3060_ == 0)
{
lean_ctor_set(v___x_3059_, 5, v___x_3062_);
lean_ctor_set(v___x_3059_, 0, v___x_3061_);
v___x_3064_ = v___x_3059_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3083_; 
v_reuseFailAlloc_3083_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3083_, 0, v___x_3061_);
lean_ctor_set(v_reuseFailAlloc_3083_, 1, v_nextMacroScope_3050_);
lean_ctor_set(v_reuseFailAlloc_3083_, 2, v_ngen_3051_);
lean_ctor_set(v_reuseFailAlloc_3083_, 3, v_auxDeclNGen_3052_);
lean_ctor_set(v_reuseFailAlloc_3083_, 4, v_traceState_3053_);
lean_ctor_set(v_reuseFailAlloc_3083_, 5, v___x_3062_);
lean_ctor_set(v_reuseFailAlloc_3083_, 6, v_recordedDeps_3054_);
lean_ctor_set(v_reuseFailAlloc_3083_, 7, v_messages_3055_);
lean_ctor_set(v_reuseFailAlloc_3083_, 8, v_infoState_3056_);
lean_ctor_set(v_reuseFailAlloc_3083_, 9, v_snapshotTasks_3057_);
v___x_3064_ = v_reuseFailAlloc_3083_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v_mctx_3067_; lean_object* v_zetaDeltaFVarIds_3068_; lean_object* v_postponed_3069_; lean_object* v_diag_3070_; lean_object* v___x_3072_; uint8_t v_isShared_3073_; uint8_t v_isSharedCheck_3081_; 
v___x_3065_ = lean_st_ref_put(v___y_3046_, v___x_3064_);
v___x_3066_ = lean_st_ref_take(v___y_3045_);
v_mctx_3067_ = lean_ctor_get(v___x_3066_, 0);
v_zetaDeltaFVarIds_3068_ = lean_ctor_get(v___x_3066_, 2);
v_postponed_3069_ = lean_ctor_get(v___x_3066_, 3);
v_diag_3070_ = lean_ctor_get(v___x_3066_, 4);
v_isSharedCheck_3081_ = !lean_is_exclusive(v___x_3066_);
if (v_isSharedCheck_3081_ == 0)
{
lean_object* v_unused_3082_; 
v_unused_3082_ = lean_ctor_get(v___x_3066_, 1);
lean_dec(v_unused_3082_);
v___x_3072_ = v___x_3066_;
v_isShared_3073_ = v_isSharedCheck_3081_;
goto v_resetjp_3071_;
}
else
{
lean_inc(v_diag_3070_);
lean_inc(v_postponed_3069_);
lean_inc(v_zetaDeltaFVarIds_3068_);
lean_inc(v_mctx_3067_);
lean_dec(v___x_3066_);
v___x_3072_ = lean_box(0);
v_isShared_3073_ = v_isSharedCheck_3081_;
goto v_resetjp_3071_;
}
v_resetjp_3071_:
{
lean_object* v___x_3074_; lean_object* v___x_3075_; lean_object* v___x_3077_; 
v___x_3074_ = lean_box(0);
v___x_3075_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6, &l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___closed__6);
if (v_isShared_3073_ == 0)
{
lean_ctor_set(v___x_3072_, 1, v___x_3075_);
v___x_3077_ = v___x_3072_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3080_; 
v_reuseFailAlloc_3080_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3080_, 0, v_mctx_3067_);
lean_ctor_set(v_reuseFailAlloc_3080_, 1, v___x_3075_);
lean_ctor_set(v_reuseFailAlloc_3080_, 2, v_zetaDeltaFVarIds_3068_);
lean_ctor_set(v_reuseFailAlloc_3080_, 3, v_postponed_3069_);
lean_ctor_set(v_reuseFailAlloc_3080_, 4, v_diag_3070_);
v___x_3077_ = v_reuseFailAlloc_3080_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
lean_object* v___x_3078_; lean_object* v___x_3079_; 
v___x_3078_ = lean_st_ref_put(v___y_3045_, v___x_3077_);
v___x_3079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3079_, 0, v___x_3074_);
return v___x_3079_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg___boxed(lean_object* v_matcherName_3086_, lean_object* v_info_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_){
_start:
{
lean_object* v_res_3091_; 
v_res_3091_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_matcherName_3086_, v_info_3087_, v___y_3088_, v___y_3089_);
lean_dec(v___y_3089_);
lean_dec(v___y_3088_);
return v_res_3091_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3093_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0));
v___x_3094_ = l_Lean_stringToMessageData(v___x_3093_);
return v___x_3094_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3096_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2));
v___x_3097_ = l_Lean_stringToMessageData(v___x_3096_);
return v___x_3097_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7(void){
_start:
{
lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; 
v___x_3103_ = lean_box(0);
v___x_3104_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6));
v___x_3105_ = l_Lean_mkConst(v___x_3104_, v___x_3103_);
return v___x_3105_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_3107_; lean_object* v___x_3108_; 
v___x_3107_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8));
v___x_3108_ = l_Lean_stringToMessageData(v___x_3107_);
return v___x_3108_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(lean_object* v___x_3109_, lean_object* v_a_3110_, lean_object* v___x_3111_, lean_object* v_zs1_3112_, lean_object* v_snd_3113_, uint8_t v___x_3114_, uint8_t v___x_3115_, uint8_t v___x_3116_, lean_object* v_alts_3117_, lean_object* v_zs2_3118_, lean_object* v___ctorRet2_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_){
_start:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; 
v___x_3125_ = lean_array_get_borrowed(v___x_3109_, v_a_3110_, v___x_3111_);
lean_inc_ref(v_zs1_3112_);
v___x_3126_ = l_Array_append___redArg(v_zs1_3112_, v_zs2_3118_);
lean_inc(v___x_3125_);
v___x_3127_ = l_Lean_Meta_instantiateForall(v___x_3125_, v___x_3126_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
if (lean_obj_tag(v___x_3127_) == 0)
{
lean_object* v_a_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v_a_3128_ = lean_ctor_get(v___x_3127_, 0);
lean_inc(v_a_3128_);
lean_dec_ref_known(v___x_3127_, 1);
v___x_3129_ = lean_box(0);
v___x_3130_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_3128_, v___x_3129_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
if (lean_obj_tag(v___x_3130_) == 0)
{
lean_object* v_a_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; 
v_a_3131_ = lean_ctor_get(v___x_3130_, 0);
lean_inc(v_a_3131_);
lean_dec_ref_known(v___x_3130_, 1);
v___x_3132_ = l_Lean_Expr_mvarId_x21(v_a_3131_);
v___x_3133_ = lean_array_get_size(v_snd_3113_);
v___x_3134_ = lean_box(0);
v___x_3135_ = lean_box(0);
lean_inc_ref(v___y_3122_);
v___x_3136_ = l_Lean_Meta_Cases_unifyEqs_x3f(v___x_3133_, v___x_3132_, v___x_3134_, v___x_3135_, v___x_3114_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
if (lean_obj_tag(v___x_3136_) == 0)
{
lean_object* v_a_3137_; 
v_a_3137_ = lean_ctor_get(v___x_3136_, 0);
lean_inc(v_a_3137_);
lean_dec_ref_known(v___x_3136_, 1);
if (lean_obj_tag(v_a_3137_) == 1)
{
lean_object* v_val_3138_; lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3185_; 
v_val_3138_ = lean_ctor_get(v_a_3137_, 0);
v_isSharedCheck_3185_ = !lean_is_exclusive(v_a_3137_);
if (v_isSharedCheck_3185_ == 0)
{
v___x_3140_ = v_a_3137_;
v_isShared_3141_ = v_isSharedCheck_3185_;
goto v_resetjp_3139_;
}
else
{
lean_inc(v_val_3138_);
lean_dec(v_a_3137_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3185_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
lean_object* v_fst_3142_; lean_object* v___x_3144_; uint8_t v_isShared_3145_; uint8_t v_isSharedCheck_3183_; 
v_fst_3142_ = lean_ctor_get(v_val_3138_, 0);
v_isSharedCheck_3183_ = !lean_is_exclusive(v_val_3138_);
if (v_isSharedCheck_3183_ == 0)
{
lean_object* v_unused_3184_; 
v_unused_3184_ = lean_ctor_get(v_val_3138_, 1);
lean_dec(v_unused_3184_);
v___x_3144_ = v_val_3138_;
v_isShared_3145_ = v_isSharedCheck_3183_;
goto v_resetjp_3143_;
}
else
{
lean_inc(v_fst_3142_);
lean_dec(v_val_3138_);
v___x_3144_ = lean_box(0);
v_isShared_3145_ = v_isSharedCheck_3183_;
goto v_resetjp_3143_;
}
v_resetjp_3143_:
{
lean_object* v___y_3147_; lean_object* v___x_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3175_ = lean_array_get_borrowed(v___x_3109_, v_alts_3117_, v___x_3111_);
v___x_3176_ = lean_array_get_size(v_zs1_3112_);
lean_dec_ref(v_zs1_3112_);
v___x_3177_ = lean_unsigned_to_nat(0u);
v___x_3178_ = lean_nat_dec_eq(v___x_3176_, v___x_3177_);
if (v___x_3178_ == 0)
{
lean_inc(v___x_3175_);
v___y_3147_ = v___x_3175_;
goto v___jp_3146_;
}
else
{
lean_object* v___x_3179_; uint8_t v___x_3180_; 
v___x_3179_ = lean_array_get_size(v_zs2_3118_);
v___x_3180_ = lean_nat_dec_eq(v___x_3179_, v___x_3177_);
if (v___x_3180_ == 0)
{
lean_inc(v___x_3175_);
v___y_3147_ = v___x_3175_;
goto v___jp_3146_;
}
else
{
lean_object* v___x_3181_; lean_object* v___x_3182_; 
v___x_3181_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7);
lean_inc(v___x_3175_);
v___x_3182_ = l_Lean_Expr_app___override(v___x_3175_, v___x_3181_);
v___y_3147_ = v___x_3182_;
goto v___jp_3146_;
}
}
v___jp_3146_:
{
uint8_t v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3150_; 
v___x_3148_ = 0;
v___x_3149_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3149_, 0, v___x_3148_);
lean_ctor_set_uint8(v___x_3149_, 1, v___x_3115_);
lean_ctor_set_uint8(v___x_3149_, 2, v___x_3114_);
lean_ctor_set_uint8(v___x_3149_, 3, v___x_3115_);
lean_inc_ref(v___y_3147_);
lean_inc(v_fst_3142_);
v___x_3150_ = l_Lean_MVarId_apply(v_fst_3142_, v___y_3147_, v___x_3149_, v___x_3135_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
if (lean_obj_tag(v___x_3150_) == 0)
{
lean_object* v_a_3151_; 
v_a_3151_ = lean_ctor_get(v___x_3150_, 0);
lean_inc(v_a_3151_);
lean_dec_ref_known(v___x_3150_, 1);
if (lean_obj_tag(v_a_3151_) == 0)
{
lean_object* v___x_3152_; 
lean_dec_ref(v___y_3147_);
lean_del_object(v___x_3144_);
lean_dec(v_fst_3142_);
lean_del_object(v___x_3140_);
v___x_3152_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_a_3131_, v___y_3121_);
if (lean_obj_tag(v___x_3152_) == 0)
{
lean_object* v_a_3153_; lean_object* v___x_3154_; 
v_a_3153_ = lean_ctor_get(v___x_3152_, 0);
lean_inc(v_a_3153_);
lean_dec_ref_known(v___x_3152_, 1);
v___x_3154_ = l_Lean_Meta_mkLambdaFVars(v___x_3126_, v_a_3153_, v___x_3114_, v___x_3115_, v___x_3114_, v___x_3115_, v___x_3116_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
lean_dec_ref(v___x_3126_);
return v___x_3154_;
}
else
{
lean_dec_ref(v___x_3126_);
return v___x_3152_;
}
}
else
{
lean_object* v___x_3155_; lean_object* v___x_3156_; lean_object* v___x_3158_; 
lean_dec(v_a_3151_);
lean_dec(v_a_3131_);
lean_dec_ref(v___x_3126_);
v___x_3155_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1);
v___x_3156_ = l_Lean_MessageData_ofExpr(v___y_3147_);
if (v_isShared_3145_ == 0)
{
lean_ctor_set_tag(v___x_3144_, 7);
lean_ctor_set(v___x_3144_, 1, v___x_3156_);
lean_ctor_set(v___x_3144_, 0, v___x_3155_);
v___x_3158_ = v___x_3144_;
goto v_reusejp_3157_;
}
else
{
lean_object* v_reuseFailAlloc_3166_; 
v_reuseFailAlloc_3166_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3166_, 0, v___x_3155_);
lean_ctor_set(v_reuseFailAlloc_3166_, 1, v___x_3156_);
v___x_3158_ = v_reuseFailAlloc_3166_;
goto v_reusejp_3157_;
}
v_reusejp_3157_:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3162_; 
v___x_3159_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3);
v___x_3160_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3158_);
lean_ctor_set(v___x_3160_, 1, v___x_3159_);
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 0, v_fst_3142_);
v___x_3162_ = v___x_3140_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v_fst_3142_);
v___x_3162_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
lean_object* v___x_3163_; lean_object* v___x_3164_; 
v___x_3163_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3163_, 0, v___x_3160_);
lean_ctor_set(v___x_3163_, 1, v___x_3162_);
v___x_3164_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_3163_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
return v___x_3164_;
}
}
}
}
else
{
lean_object* v_a_3167_; lean_object* v___x_3169_; uint8_t v_isShared_3170_; uint8_t v_isSharedCheck_3174_; 
lean_dec_ref(v___y_3147_);
lean_del_object(v___x_3144_);
lean_dec(v_fst_3142_);
lean_del_object(v___x_3140_);
lean_dec(v_a_3131_);
lean_dec_ref(v___x_3126_);
v_a_3167_ = lean_ctor_get(v___x_3150_, 0);
v_isSharedCheck_3174_ = !lean_is_exclusive(v___x_3150_);
if (v_isSharedCheck_3174_ == 0)
{
v___x_3169_ = v___x_3150_;
v_isShared_3170_ = v_isSharedCheck_3174_;
goto v_resetjp_3168_;
}
else
{
lean_inc(v_a_3167_);
lean_dec(v___x_3150_);
v___x_3169_ = lean_box(0);
v_isShared_3170_ = v_isSharedCheck_3174_;
goto v_resetjp_3168_;
}
v_resetjp_3168_:
{
lean_object* v___x_3172_; 
if (v_isShared_3170_ == 0)
{
v___x_3172_ = v___x_3169_;
goto v_reusejp_3171_;
}
else
{
lean_object* v_reuseFailAlloc_3173_; 
v_reuseFailAlloc_3173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3173_, 0, v_a_3167_);
v___x_3172_ = v_reuseFailAlloc_3173_;
goto v_reusejp_3171_;
}
v_reusejp_3171_:
{
return v___x_3172_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3186_; lean_object* v___x_3187_; 
lean_dec(v_a_3137_);
lean_dec(v_a_3131_);
lean_dec_ref(v___x_3126_);
lean_dec_ref(v_zs1_3112_);
v___x_3186_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9);
v___x_3187_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__23___redArg(v___x_3186_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_);
return v___x_3187_;
}
}
else
{
lean_object* v_a_3188_; lean_object* v___x_3190_; uint8_t v_isShared_3191_; uint8_t v_isSharedCheck_3195_; 
lean_dec(v_a_3131_);
lean_dec_ref(v___x_3126_);
lean_dec_ref(v_zs1_3112_);
v_a_3188_ = lean_ctor_get(v___x_3136_, 0);
v_isSharedCheck_3195_ = !lean_is_exclusive(v___x_3136_);
if (v_isSharedCheck_3195_ == 0)
{
v___x_3190_ = v___x_3136_;
v_isShared_3191_ = v_isSharedCheck_3195_;
goto v_resetjp_3189_;
}
else
{
lean_inc(v_a_3188_);
lean_dec(v___x_3136_);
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
lean_dec_ref(v___x_3126_);
lean_dec_ref(v_zs1_3112_);
return v___x_3130_;
}
}
else
{
lean_dec_ref(v___x_3126_);
lean_dec_ref(v_zs1_3112_);
return v___x_3127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed(lean_object* v___x_3196_, lean_object* v_a_3197_, lean_object* v___x_3198_, lean_object* v_zs1_3199_, lean_object* v_snd_3200_, lean_object* v___x_3201_, lean_object* v___x_3202_, lean_object* v___x_3203_, lean_object* v_alts_3204_, lean_object* v_zs2_3205_, lean_object* v___ctorRet2_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_){
_start:
{
uint8_t v___x_15090__boxed_3212_; uint8_t v___x_15091__boxed_3213_; uint8_t v___x_15092__boxed_3214_; lean_object* v_res_3215_; 
v___x_15090__boxed_3212_ = lean_unbox(v___x_3201_);
v___x_15091__boxed_3213_ = lean_unbox(v___x_3202_);
v___x_15092__boxed_3214_ = lean_unbox(v___x_3203_);
v_res_3215_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(v___x_3196_, v_a_3197_, v___x_3198_, v_zs1_3199_, v_snd_3200_, v___x_15090__boxed_3212_, v___x_15091__boxed_3213_, v___x_15092__boxed_3214_, v_alts_3204_, v_zs2_3205_, v___ctorRet2_3206_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
lean_dec(v___y_3210_);
lean_dec_ref(v___y_3209_);
lean_dec(v___y_3208_);
lean_dec_ref(v___y_3207_);
lean_dec_ref(v___ctorRet2_3206_);
lean_dec_ref(v_zs2_3205_);
lean_dec_ref(v_alts_3204_);
lean_dec_ref(v_snd_3200_);
lean_dec(v___x_3198_);
lean_dec_ref(v_a_3197_);
lean_dec_ref(v___x_3196_);
return v_res_3215_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(lean_object* v___x_3216_, lean_object* v_a_3217_, lean_object* v___x_3218_, lean_object* v_snd_3219_, uint8_t v___x_3220_, uint8_t v___x_3221_, uint8_t v___x_3222_, lean_object* v_alts_3223_, lean_object* v_a_3224_, lean_object* v_zs1_3225_, lean_object* v___ctorRet1_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_){
_start:
{
lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___f_3235_; lean_object* v___x_3236_; 
v___x_3232_ = lean_box(v___x_3220_);
v___x_3233_ = lean_box(v___x_3221_);
v___x_3234_ = lean_box(v___x_3222_);
v___f_3235_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed), 16, 9);
lean_closure_set(v___f_3235_, 0, v___x_3216_);
lean_closure_set(v___f_3235_, 1, v_a_3217_);
lean_closure_set(v___f_3235_, 2, v___x_3218_);
lean_closure_set(v___f_3235_, 3, v_zs1_3225_);
lean_closure_set(v___f_3235_, 4, v_snd_3219_);
lean_closure_set(v___f_3235_, 5, v___x_3232_);
lean_closure_set(v___f_3235_, 6, v___x_3233_);
lean_closure_set(v___f_3235_, 7, v___x_3234_);
lean_closure_set(v___f_3235_, 8, v_alts_3223_);
v___x_3236_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_3224_, v___f_3235_, v___x_3220_, v___y_3227_, v___y_3228_, v___y_3229_, v___y_3230_);
return v___x_3236_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed(lean_object* v___x_3237_, lean_object* v_a_3238_, lean_object* v___x_3239_, lean_object* v_snd_3240_, lean_object* v___x_3241_, lean_object* v___x_3242_, lean_object* v___x_3243_, lean_object* v_alts_3244_, lean_object* v_a_3245_, lean_object* v_zs1_3246_, lean_object* v___ctorRet1_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_){
_start:
{
uint8_t v___x_15289__boxed_3253_; uint8_t v___x_15290__boxed_3254_; uint8_t v___x_15291__boxed_3255_; lean_object* v_res_3256_; 
v___x_15289__boxed_3253_ = lean_unbox(v___x_3241_);
v___x_15290__boxed_3254_ = lean_unbox(v___x_3242_);
v___x_15291__boxed_3255_ = lean_unbox(v___x_3243_);
v_res_3256_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(v___x_3237_, v_a_3238_, v___x_3239_, v_snd_3240_, v___x_15289__boxed_3253_, v___x_15290__boxed_3254_, v___x_15291__boxed_3255_, v_alts_3244_, v_a_3245_, v_zs1_3246_, v___ctorRet1_3247_, v___y_3248_, v___y_3249_, v___y_3250_, v___y_3251_);
lean_dec(v___y_3251_);
lean_dec_ref(v___y_3250_);
lean_dec(v___y_3249_);
lean_dec_ref(v___y_3248_);
lean_dec_ref(v___ctorRet1_3247_);
return v_res_3256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(lean_object* v_tail_3257_, lean_object* v_params_3258_, lean_object* v_a_3259_, lean_object* v_snd_3260_, lean_object* v_alts_3261_, size_t v_sz_3262_, size_t v_i_3263_, lean_object* v_bs_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_){
_start:
{
uint8_t v___x_3270_; 
v___x_3270_ = lean_usize_dec_lt(v_i_3263_, v_sz_3262_);
if (v___x_3270_ == 0)
{
lean_object* v___x_3271_; 
lean_dec_ref(v_alts_3261_);
lean_dec_ref(v_snd_3260_);
lean_dec_ref(v_a_3259_);
lean_dec(v_tail_3257_);
v___x_3271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3271_, 0, v_bs_3264_);
return v___x_3271_;
}
else
{
lean_object* v___x_3272_; uint8_t v___x_3273_; uint8_t v___x_3274_; lean_object* v_v_3275_; lean_object* v___x_3276_; lean_object* v_bs_x27_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; 
v___x_3272_ = l_Lean_instInhabitedExpr;
v___x_3273_ = 0;
v___x_3274_ = 1;
v_v_3275_ = lean_array_uget(v_bs_3264_, v_i_3263_);
v___x_3276_ = lean_unsigned_to_nat(0u);
v_bs_x27_3277_ = lean_array_uset(v_bs_3264_, v_i_3263_, v___x_3276_);
v___x_3278_ = lean_usize_to_nat(v_i_3263_);
lean_inc(v_tail_3257_);
v___x_3279_ = l_Lean_mkConst(v_v_3275_, v_tail_3257_);
v___x_3280_ = l_Lean_mkAppN(v___x_3279_, v_params_3258_);
v___x_3281_ = lean_infer_type(v___x_3280_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_);
if (lean_obj_tag(v___x_3281_) == 0)
{
lean_object* v_a_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___f_3286_; lean_object* v___x_3287_; 
v_a_3282_ = lean_ctor_get(v___x_3281_, 0);
lean_inc_n(v_a_3282_, 2);
lean_dec_ref_known(v___x_3281_, 1);
v___x_3283_ = lean_box(v___x_3273_);
v___x_3284_ = lean_box(v___x_3270_);
v___x_3285_ = lean_box(v___x_3274_);
lean_inc_ref(v_alts_3261_);
lean_inc_ref(v_snd_3260_);
lean_inc_ref(v_a_3259_);
v___f_3286_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3286_, 0, v___x_3272_);
lean_closure_set(v___f_3286_, 1, v_a_3259_);
lean_closure_set(v___f_3286_, 2, v___x_3278_);
lean_closure_set(v___f_3286_, 3, v_snd_3260_);
lean_closure_set(v___f_3286_, 4, v___x_3283_);
lean_closure_set(v___f_3286_, 5, v___x_3284_);
lean_closure_set(v___f_3286_, 6, v___x_3285_);
lean_closure_set(v___f_3286_, 7, v_alts_3261_);
lean_closure_set(v___f_3286_, 8, v_a_3282_);
v___x_3287_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__3___redArg(v_a_3282_, v___f_3286_, v___x_3273_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_);
if (lean_obj_tag(v___x_3287_) == 0)
{
lean_object* v_a_3288_; size_t v___x_3289_; size_t v___x_3290_; lean_object* v___x_3291_; 
v_a_3288_ = lean_ctor_get(v___x_3287_, 0);
lean_inc(v_a_3288_);
lean_dec_ref_known(v___x_3287_, 1);
v___x_3289_ = ((size_t)1ULL);
v___x_3290_ = lean_usize_add(v_i_3263_, v___x_3289_);
v___x_3291_ = lean_array_uset(v_bs_x27_3277_, v_i_3263_, v_a_3288_);
v_i_3263_ = v___x_3290_;
v_bs_3264_ = v___x_3291_;
goto _start;
}
else
{
lean_object* v_a_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3300_; 
lean_dec_ref(v_bs_x27_3277_);
lean_dec_ref(v_alts_3261_);
lean_dec_ref(v_snd_3260_);
lean_dec_ref(v_a_3259_);
lean_dec(v_tail_3257_);
v_a_3293_ = lean_ctor_get(v___x_3287_, 0);
v_isSharedCheck_3300_ = !lean_is_exclusive(v___x_3287_);
if (v_isSharedCheck_3300_ == 0)
{
v___x_3295_ = v___x_3287_;
v_isShared_3296_ = v_isSharedCheck_3300_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_a_3293_);
lean_dec(v___x_3287_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3300_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v___x_3298_; 
if (v_isShared_3296_ == 0)
{
v___x_3298_ = v___x_3295_;
goto v_reusejp_3297_;
}
else
{
lean_object* v_reuseFailAlloc_3299_; 
v_reuseFailAlloc_3299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3299_, 0, v_a_3293_);
v___x_3298_ = v_reuseFailAlloc_3299_;
goto v_reusejp_3297_;
}
v_reusejp_3297_:
{
return v___x_3298_;
}
}
}
}
else
{
lean_object* v_a_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3308_; 
lean_dec(v___x_3278_);
lean_dec_ref(v_bs_x27_3277_);
lean_dec_ref(v_alts_3261_);
lean_dec_ref(v_snd_3260_);
lean_dec_ref(v_a_3259_);
lean_dec(v_tail_3257_);
v_a_3301_ = lean_ctor_get(v___x_3281_, 0);
v_isSharedCheck_3308_ = !lean_is_exclusive(v___x_3281_);
if (v_isSharedCheck_3308_ == 0)
{
v___x_3303_ = v___x_3281_;
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_a_3301_);
lean_dec(v___x_3281_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3308_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___x_3306_; 
if (v_isShared_3304_ == 0)
{
v___x_3306_ = v___x_3303_;
goto v_reusejp_3305_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v_a_3301_);
v___x_3306_ = v_reuseFailAlloc_3307_;
goto v_reusejp_3305_;
}
v_reusejp_3305_:
{
return v___x_3306_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___boxed(lean_object* v_tail_3309_, lean_object* v_params_3310_, lean_object* v_a_3311_, lean_object* v_snd_3312_, lean_object* v_alts_3313_, lean_object* v_sz_3314_, lean_object* v_i_3315_, lean_object* v_bs_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_){
_start:
{
size_t v_sz_boxed_3322_; size_t v_i_boxed_3323_; lean_object* v_res_3324_; 
v_sz_boxed_3322_ = lean_unbox_usize(v_sz_3314_);
lean_dec(v_sz_3314_);
v_i_boxed_3323_ = lean_unbox_usize(v_i_3315_);
lean_dec(v_i_3315_);
v_res_3324_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_3309_, v_params_3310_, v_a_3311_, v_snd_3312_, v_alts_3313_, v_sz_boxed_3322_, v_i_boxed_3323_, v_bs_3316_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_);
lean_dec(v___y_3320_);
lean_dec_ref(v___y_3319_);
lean_dec(v___y_3318_);
lean_dec_ref(v___y_3317_);
lean_dec_ref(v_params_3310_);
return v_res_3324_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___lam__3___closed__0(void){
_start:
{
lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; 
v___x_3325_ = lean_box(0);
v___x_3326_ = lean_unsigned_to_nat(16u);
v___x_3327_ = lean_mk_array(v___x_3326_, v___x_3325_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3(lean_object* v_motive_3328_, lean_object* v___x_3329_, uint8_t v___x_3330_, uint8_t v___x_3331_, uint8_t v___x_3332_, lean_object* v_ism1_x27_3333_, lean_object* v_is_3334_, lean_object* v___x_3335_, lean_object* v___x_3336_, lean_object* v___x_3337_, lean_object* v___x_3338_, lean_object* v_params_3339_, lean_object* v___x_3340_, lean_object* v___x_3341_, lean_object* v_heq_3342_, lean_object* v_val_3343_, lean_object* v_tail_3344_, lean_object* v_alts_3345_, size_t v_sz_3346_, size_t v___x_3347_, lean_object* v___x_3348_, lean_object* v___x_3349_, lean_object* v_declName_3350_, lean_object* v_levelParams_3351_, lean_object* v_numIndices_3352_, lean_object* v___x_3353_, lean_object* v___x_3354_, lean_object* v_numParams_3355_, lean_object* v_snd_3356_, lean_object* v_ism2_x27_3357_, lean_object* v_x_3358_, lean_object* v___y_3359_, lean_object* v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_){
_start:
{
lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___f_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3364_ = lean_box(v___x_3330_);
v___x_3365_ = lean_box(v___x_3331_);
v___x_3366_ = lean_box(v___x_3332_);
lean_inc_ref(v___x_3335_);
lean_inc_ref_n(v_is_3334_, 2);
lean_inc_ref(v_ism1_x27_3333_);
lean_inc_ref(v_motive_3328_);
v___f_3367_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3367_, 0, v_motive_3328_);
lean_closure_set(v___f_3367_, 1, v___x_3329_);
lean_closure_set(v___f_3367_, 2, v___x_3364_);
lean_closure_set(v___f_3367_, 3, v___x_3365_);
lean_closure_set(v___f_3367_, 4, v___x_3366_);
lean_closure_set(v___f_3367_, 5, v_ism1_x27_3333_);
lean_closure_set(v___f_3367_, 6, v_ism2_x27_3357_);
lean_closure_set(v___f_3367_, 7, v_is_3334_);
lean_closure_set(v___f_3367_, 8, v___x_3335_);
lean_inc_ref(v___x_3336_);
v___x_3368_ = lean_array_push(v_is_3334_, v___x_3336_);
v___x_3369_ = l_Lean_Meta_withNewEqs___redArg(v___x_3368_, v_ism1_x27_3333_, v___f_3367_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
if (lean_obj_tag(v___x_3369_) == 0)
{
lean_object* v_a_3370_; lean_object* v_fst_3371_; lean_object* v_snd_3372_; lean_object* v___x_3374_; uint8_t v_isShared_3375_; uint8_t v_isSharedCheck_3470_; 
v_a_3370_ = lean_ctor_get(v___x_3369_, 0);
lean_inc(v_a_3370_);
lean_dec_ref_known(v___x_3369_, 1);
v_fst_3371_ = lean_ctor_get(v_a_3370_, 0);
v_snd_3372_ = lean_ctor_get(v_a_3370_, 1);
v_isSharedCheck_3470_ = !lean_is_exclusive(v_a_3370_);
if (v_isSharedCheck_3470_ == 0)
{
v___x_3374_ = v_a_3370_;
v_isShared_3375_ = v_isSharedCheck_3470_;
goto v_resetjp_3373_;
}
else
{
lean_inc(v_snd_3372_);
lean_inc(v_fst_3371_);
lean_dec(v_a_3370_);
v___x_3374_ = lean_box(0);
v_isShared_3375_ = v_isSharedCheck_3470_;
goto v_resetjp_3373_;
}
v_resetjp_3373_:
{
lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3376_ = l_Lean_mkConst(v___x_3337_, v___x_3338_);
v___x_3377_ = l_Lean_mkAppN(v___x_3376_, v_params_3339_);
v___x_3378_ = l_Lean_Expr_app___override(v___x_3377_, v_fst_3371_);
lean_inc_ref(v_is_3334_);
v___x_3379_ = l_Array_append___redArg(v_is_3334_, v___x_3340_);
v___x_3380_ = l_Array_append___redArg(v___x_3379_, v_is_3334_);
v___x_3381_ = l_Array_append___redArg(v___x_3380_, v___x_3341_);
v___x_3382_ = l_Lean_mkAppN(v___x_3378_, v___x_3381_);
lean_dec_ref(v___x_3381_);
lean_inc_ref(v_heq_3342_);
v___x_3383_ = l_Lean_Expr_app___override(v___x_3382_, v_heq_3342_);
v___x_3384_ = l_Lean_InductiveVal_numCtors(v_val_3343_);
lean_inc_ref(v___x_3383_);
v___x_3385_ = l_Lean_Meta_inferArgumentTypesN(v___x_3384_, v___x_3383_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
if (lean_obj_tag(v___x_3385_) == 0)
{
lean_object* v_a_3386_; lean_object* v___x_3387_; 
v_a_3386_ = lean_ctor_get(v___x_3385_, 0);
lean_inc(v_a_3386_);
lean_dec_ref_known(v___x_3385_, 1);
lean_inc_ref(v_alts_3345_);
lean_inc(v_snd_3372_);
v___x_3387_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_3344_, v_params_3339_, v_a_3386_, v_snd_3372_, v_alts_3345_, v_sz_3346_, v___x_3347_, v___x_3348_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
if (lean_obj_tag(v___x_3387_) == 0)
{
lean_object* v_a_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; 
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3388_);
lean_dec_ref_known(v___x_3387_, 1);
v___x_3389_ = l_Lean_mkAppN(v___x_3383_, v_a_3388_);
lean_dec(v_a_3388_);
v___x_3390_ = l_Lean_mkAppN(v___x_3389_, v_snd_3372_);
lean_dec(v_snd_3372_);
lean_inc_ref(v___x_3349_);
v___x_3391_ = lean_array_push(v___x_3349_, v_motive_3328_);
v___x_3392_ = l_Array_append___redArg(v_params_3339_, v___x_3391_);
lean_dec_ref(v___x_3391_);
v___x_3393_ = l_Array_append___redArg(v___x_3392_, v_is_3334_);
lean_dec_ref(v_is_3334_);
v___x_3394_ = lean_unsigned_to_nat(2u);
v___x_3395_ = lean_mk_empty_array_with_capacity(v___x_3394_);
v___x_3396_ = lean_array_push(v___x_3395_, v___x_3336_);
v___x_3397_ = lean_array_push(v___x_3396_, v___x_3335_);
v___x_3398_ = l_Array_append___redArg(v___x_3393_, v___x_3397_);
lean_dec_ref(v___x_3397_);
v___x_3399_ = lean_array_push(v___x_3349_, v_heq_3342_);
v___x_3400_ = l_Array_append___redArg(v___x_3398_, v___x_3399_);
lean_dec_ref(v___x_3399_);
v___x_3401_ = l_Array_append___redArg(v___x_3400_, v_alts_3345_);
lean_dec_ref(v_alts_3345_);
v___x_3402_ = l_Lean_Meta_mkLambdaFVars(v___x_3401_, v___x_3390_, v___x_3330_, v___x_3331_, v___x_3330_, v___x_3331_, v___x_3332_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
lean_dec_ref(v___x_3401_);
if (lean_obj_tag(v___x_3402_) == 0)
{
lean_object* v_a_3403_; lean_object* v___x_3404_; 
v_a_3403_ = lean_ctor_get(v___x_3402_, 0);
lean_inc_n(v_a_3403_, 2);
lean_dec_ref_known(v___x_3402_, 1);
v___x_3404_ = lean_infer_type(v_a_3403_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
if (lean_obj_tag(v___x_3404_) == 0)
{
lean_object* v_a_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v_a_3408_; lean_object* v___x_3410_; uint8_t v_isShared_3411_; uint8_t v_isSharedCheck_3437_; 
v_a_3405_ = lean_ctor_get(v___x_3404_, 0);
lean_inc(v_a_3405_);
lean_dec_ref_known(v___x_3404_, 1);
v___x_3406_ = lean_box(1);
lean_inc(v_declName_3350_);
v___x_3407_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_declName_3350_, v_levelParams_3351_, v_a_3405_, v_a_3403_, v___x_3406_, v___y_3362_);
v_a_3408_ = lean_ctor_get(v___x_3407_, 0);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___x_3407_);
if (v_isSharedCheck_3437_ == 0)
{
v___x_3410_ = v___x_3407_;
v_isShared_3411_ = v_isSharedCheck_3437_;
goto v_resetjp_3409_;
}
else
{
lean_inc(v_a_3408_);
lean_dec(v___x_3407_);
v___x_3410_ = lean_box(0);
v_isShared_3411_ = v_isSharedCheck_3437_;
goto v_resetjp_3409_;
}
v_resetjp_3409_:
{
lean_object* v___x_3413_; 
if (v_isShared_3411_ == 0)
{
lean_ctor_set_tag(v___x_3410_, 1);
v___x_3413_ = v___x_3410_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3436_; 
v_reuseFailAlloc_3436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3436_, 0, v_a_3408_);
v___x_3413_ = v_reuseFailAlloc_3436_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
lean_object* v___x_3414_; lean_object* v___f_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3422_; 
v___x_3414_ = lean_box(v___x_3330_);
lean_inc_ref(v___x_3413_);
v___f_3415_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__2___boxed), 7, 2);
lean_closure_set(v___f_3415_, 0, v___x_3413_);
lean_closure_set(v___f_3415_, 1, v___x_3414_);
v___x_3416_ = lean_nat_add(v_numIndices_3352_, v___x_3353_);
lean_inc(v___x_3354_);
v___x_3417_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3417_, 0, v___x_3354_);
v___x_3418_ = lean_box(0);
lean_inc(v___x_3416_);
v___x_3419_ = lean_mk_array(v___x_3416_, v___x_3418_);
v___x_3420_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___lam__3___closed__0, &l_Lean_mkCasesOnSameCtor___lam__3___closed__0_once, _init_l_Lean_mkCasesOnSameCtor___lam__3___closed__0);
if (v_isShared_3375_ == 0)
{
lean_ctor_set(v___x_3374_, 1, v___x_3420_);
lean_ctor_set(v___x_3374_, 0, v___x_3354_);
v___x_3422_ = v___x_3374_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3435_; 
v_reuseFailAlloc_3435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3435_, 0, v___x_3354_);
lean_ctor_set(v_reuseFailAlloc_3435_, 1, v___x_3420_);
v___x_3422_ = v_reuseFailAlloc_3435_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
lean_object* v___x_3423_; uint8_t v___y_3425_; uint8_t v___x_3434_; 
v___x_3423_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3423_, 0, v_numParams_3355_);
lean_ctor_set(v___x_3423_, 1, v___x_3416_);
lean_ctor_set(v___x_3423_, 2, v_snd_3356_);
lean_ctor_set(v___x_3423_, 3, v___x_3417_);
lean_ctor_set(v___x_3423_, 4, v___x_3419_);
lean_ctor_set(v___x_3423_, 5, v___x_3422_);
v___x_3434_ = l_Lean_isPrivateName(v_declName_3350_);
if (v___x_3434_ == 0)
{
v___y_3425_ = v___x_3331_;
goto v___jp_3424_;
}
else
{
v___y_3425_ = v___x_3330_;
goto v___jp_3424_;
}
v___jp_3424_:
{
lean_object* v___x_3426_; 
v___x_3426_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v___f_3415_, v___y_3425_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
if (lean_obj_tag(v___x_3426_) == 0)
{
lean_object* v___x_3427_; lean_object* v___x_3428_; 
lean_dec_ref_known(v___x_3426_, 1);
v___x_3427_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v_declName_3350_);
v___x_3428_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v___x_3427_, v_declName_3350_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
if (lean_obj_tag(v___x_3428_) == 0)
{
lean_object* v___x_3429_; uint8_t v___x_3430_; lean_object* v___x_3431_; 
lean_dec_ref_known(v___x_3428_, 1);
lean_inc_n(v_declName_3350_, 2);
v___x_3429_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_declName_3350_, v___x_3423_, v___y_3360_, v___y_3362_);
lean_dec_ref(v___x_3429_);
v___x_3430_ = 0;
v___x_3431_ = l_Lean_Meta_setInlineAttribute(v_declName_3350_, v___x_3430_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_);
if (lean_obj_tag(v___x_3431_) == 0)
{
lean_object* v___x_3432_; 
lean_dec_ref_known(v___x_3431_, 1);
v___x_3432_ = l_Lean_enableRealizationsForConst(v_declName_3350_, v___y_3361_, v___y_3362_);
if (lean_obj_tag(v___x_3432_) == 0)
{
lean_object* v___x_3433_; 
lean_dec_ref_known(v___x_3432_, 1);
v___x_3433_ = l_Lean_compileDecl(v___x_3413_, v___x_3331_, v___y_3361_, v___y_3362_);
return v___x_3433_;
}
else
{
lean_dec_ref(v___x_3413_);
return v___x_3432_;
}
}
else
{
lean_dec_ref(v___x_3413_);
lean_dec(v_declName_3350_);
return v___x_3431_;
}
}
else
{
lean_dec_ref_known(v___x_3423_, 6);
lean_dec_ref(v___x_3413_);
lean_dec(v_declName_3350_);
return v___x_3428_;
}
}
else
{
lean_dec_ref_known(v___x_3423_, 6);
lean_dec_ref(v___x_3413_);
lean_dec(v_declName_3350_);
return v___x_3426_;
}
}
}
}
}
}
else
{
lean_object* v_a_3438_; lean_object* v___x_3440_; uint8_t v_isShared_3441_; uint8_t v_isSharedCheck_3445_; 
lean_dec(v_a_3403_);
lean_del_object(v___x_3374_);
lean_dec_ref(v_snd_3356_);
lean_dec(v_numParams_3355_);
lean_dec(v___x_3354_);
lean_dec(v_levelParams_3351_);
lean_dec(v_declName_3350_);
v_a_3438_ = lean_ctor_get(v___x_3404_, 0);
v_isSharedCheck_3445_ = !lean_is_exclusive(v___x_3404_);
if (v_isSharedCheck_3445_ == 0)
{
v___x_3440_ = v___x_3404_;
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
else
{
lean_inc(v_a_3438_);
lean_dec(v___x_3404_);
v___x_3440_ = lean_box(0);
v_isShared_3441_ = v_isSharedCheck_3445_;
goto v_resetjp_3439_;
}
v_resetjp_3439_:
{
lean_object* v___x_3443_; 
if (v_isShared_3441_ == 0)
{
v___x_3443_ = v___x_3440_;
goto v_reusejp_3442_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v_a_3438_);
v___x_3443_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3442_;
}
v_reusejp_3442_:
{
return v___x_3443_;
}
}
}
}
else
{
lean_object* v_a_3446_; lean_object* v___x_3448_; uint8_t v_isShared_3449_; uint8_t v_isSharedCheck_3453_; 
lean_del_object(v___x_3374_);
lean_dec_ref(v_snd_3356_);
lean_dec(v_numParams_3355_);
lean_dec(v___x_3354_);
lean_dec(v_levelParams_3351_);
lean_dec(v_declName_3350_);
v_a_3446_ = lean_ctor_get(v___x_3402_, 0);
v_isSharedCheck_3453_ = !lean_is_exclusive(v___x_3402_);
if (v_isSharedCheck_3453_ == 0)
{
v___x_3448_ = v___x_3402_;
v_isShared_3449_ = v_isSharedCheck_3453_;
goto v_resetjp_3447_;
}
else
{
lean_inc(v_a_3446_);
lean_dec(v___x_3402_);
v___x_3448_ = lean_box(0);
v_isShared_3449_ = v_isSharedCheck_3453_;
goto v_resetjp_3447_;
}
v_resetjp_3447_:
{
lean_object* v___x_3451_; 
if (v_isShared_3449_ == 0)
{
v___x_3451_ = v___x_3448_;
goto v_reusejp_3450_;
}
else
{
lean_object* v_reuseFailAlloc_3452_; 
v_reuseFailAlloc_3452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3452_, 0, v_a_3446_);
v___x_3451_ = v_reuseFailAlloc_3452_;
goto v_reusejp_3450_;
}
v_reusejp_3450_:
{
return v___x_3451_;
}
}
}
}
else
{
lean_object* v_a_3454_; lean_object* v___x_3456_; uint8_t v_isShared_3457_; uint8_t v_isSharedCheck_3461_; 
lean_dec_ref(v___x_3383_);
lean_del_object(v___x_3374_);
lean_dec(v_snd_3372_);
lean_dec_ref(v_snd_3356_);
lean_dec(v_numParams_3355_);
lean_dec(v___x_3354_);
lean_dec(v_levelParams_3351_);
lean_dec(v_declName_3350_);
lean_dec_ref(v___x_3349_);
lean_dec_ref(v_alts_3345_);
lean_dec_ref(v_heq_3342_);
lean_dec_ref(v_params_3339_);
lean_dec_ref(v___x_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_is_3334_);
lean_dec_ref(v_motive_3328_);
v_a_3454_ = lean_ctor_get(v___x_3387_, 0);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3387_);
if (v_isSharedCheck_3461_ == 0)
{
v___x_3456_ = v___x_3387_;
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
else
{
lean_inc(v_a_3454_);
lean_dec(v___x_3387_);
v___x_3456_ = lean_box(0);
v_isShared_3457_ = v_isSharedCheck_3461_;
goto v_resetjp_3455_;
}
v_resetjp_3455_:
{
lean_object* v___x_3459_; 
if (v_isShared_3457_ == 0)
{
v___x_3459_ = v___x_3456_;
goto v_reusejp_3458_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v_a_3454_);
v___x_3459_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3458_;
}
v_reusejp_3458_:
{
return v___x_3459_;
}
}
}
}
else
{
lean_object* v_a_3462_; lean_object* v___x_3464_; uint8_t v_isShared_3465_; uint8_t v_isSharedCheck_3469_; 
lean_dec_ref(v___x_3383_);
lean_del_object(v___x_3374_);
lean_dec(v_snd_3372_);
lean_dec_ref(v_snd_3356_);
lean_dec(v_numParams_3355_);
lean_dec(v___x_3354_);
lean_dec(v_levelParams_3351_);
lean_dec(v_declName_3350_);
lean_dec_ref(v___x_3349_);
lean_dec_ref(v___x_3348_);
lean_dec_ref(v_alts_3345_);
lean_dec(v_tail_3344_);
lean_dec_ref(v_heq_3342_);
lean_dec_ref(v_params_3339_);
lean_dec_ref(v___x_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_is_3334_);
lean_dec_ref(v_motive_3328_);
v_a_3462_ = lean_ctor_get(v___x_3385_, 0);
v_isSharedCheck_3469_ = !lean_is_exclusive(v___x_3385_);
if (v_isSharedCheck_3469_ == 0)
{
v___x_3464_ = v___x_3385_;
v_isShared_3465_ = v_isSharedCheck_3469_;
goto v_resetjp_3463_;
}
else
{
lean_inc(v_a_3462_);
lean_dec(v___x_3385_);
v___x_3464_ = lean_box(0);
v_isShared_3465_ = v_isSharedCheck_3469_;
goto v_resetjp_3463_;
}
v_resetjp_3463_:
{
lean_object* v___x_3467_; 
if (v_isShared_3465_ == 0)
{
v___x_3467_ = v___x_3464_;
goto v_reusejp_3466_;
}
else
{
lean_object* v_reuseFailAlloc_3468_; 
v_reuseFailAlloc_3468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3468_, 0, v_a_3462_);
v___x_3467_ = v_reuseFailAlloc_3468_;
goto v_reusejp_3466_;
}
v_reusejp_3466_:
{
return v___x_3467_;
}
}
}
}
}
else
{
lean_object* v_a_3471_; lean_object* v___x_3473_; uint8_t v_isShared_3474_; uint8_t v_isSharedCheck_3478_; 
lean_dec_ref(v_snd_3356_);
lean_dec(v_numParams_3355_);
lean_dec(v___x_3354_);
lean_dec(v_levelParams_3351_);
lean_dec(v_declName_3350_);
lean_dec_ref(v___x_3349_);
lean_dec_ref(v___x_3348_);
lean_dec_ref(v_alts_3345_);
lean_dec(v_tail_3344_);
lean_dec_ref(v_heq_3342_);
lean_dec_ref(v_params_3339_);
lean_dec(v___x_3338_);
lean_dec(v___x_3337_);
lean_dec_ref(v___x_3336_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v_is_3334_);
lean_dec_ref(v_motive_3328_);
v_a_3471_ = lean_ctor_get(v___x_3369_, 0);
v_isSharedCheck_3478_ = !lean_is_exclusive(v___x_3369_);
if (v_isSharedCheck_3478_ == 0)
{
v___x_3473_ = v___x_3369_;
v_isShared_3474_ = v_isSharedCheck_3478_;
goto v_resetjp_3472_;
}
else
{
lean_inc(v_a_3471_);
lean_dec(v___x_3369_);
v___x_3473_ = lean_box(0);
v_isShared_3474_ = v_isSharedCheck_3478_;
goto v_resetjp_3472_;
}
v_resetjp_3472_:
{
lean_object* v___x_3476_; 
if (v_isShared_3474_ == 0)
{
v___x_3476_ = v___x_3473_;
goto v_reusejp_3475_;
}
else
{
lean_object* v_reuseFailAlloc_3477_; 
v_reuseFailAlloc_3477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3477_, 0, v_a_3471_);
v___x_3476_ = v_reuseFailAlloc_3477_;
goto v_reusejp_3475_;
}
v_reusejp_3475_:
{
return v___x_3476_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3___boxed(lean_object** _args){
lean_object* v_motive_3479_ = _args[0];
lean_object* v___x_3480_ = _args[1];
lean_object* v___x_3481_ = _args[2];
lean_object* v___x_3482_ = _args[3];
lean_object* v___x_3483_ = _args[4];
lean_object* v_ism1_x27_3484_ = _args[5];
lean_object* v_is_3485_ = _args[6];
lean_object* v___x_3486_ = _args[7];
lean_object* v___x_3487_ = _args[8];
lean_object* v___x_3488_ = _args[9];
lean_object* v___x_3489_ = _args[10];
lean_object* v_params_3490_ = _args[11];
lean_object* v___x_3491_ = _args[12];
lean_object* v___x_3492_ = _args[13];
lean_object* v_heq_3493_ = _args[14];
lean_object* v_val_3494_ = _args[15];
lean_object* v_tail_3495_ = _args[16];
lean_object* v_alts_3496_ = _args[17];
lean_object* v_sz_3497_ = _args[18];
lean_object* v___x_3498_ = _args[19];
lean_object* v___x_3499_ = _args[20];
lean_object* v___x_3500_ = _args[21];
lean_object* v_declName_3501_ = _args[22];
lean_object* v_levelParams_3502_ = _args[23];
lean_object* v_numIndices_3503_ = _args[24];
lean_object* v___x_3504_ = _args[25];
lean_object* v___x_3505_ = _args[26];
lean_object* v_numParams_3506_ = _args[27];
lean_object* v_snd_3507_ = _args[28];
lean_object* v_ism2_x27_3508_ = _args[29];
lean_object* v_x_3509_ = _args[30];
lean_object* v___y_3510_ = _args[31];
lean_object* v___y_3511_ = _args[32];
lean_object* v___y_3512_ = _args[33];
lean_object* v___y_3513_ = _args[34];
lean_object* v___y_3514_ = _args[35];
_start:
{
uint8_t v___x_15439__boxed_3515_; uint8_t v___x_15440__boxed_3516_; uint8_t v___x_15441__boxed_3517_; size_t v_sz_boxed_3518_; size_t v___x_15450__boxed_3519_; lean_object* v_res_3520_; 
v___x_15439__boxed_3515_ = lean_unbox(v___x_3481_);
v___x_15440__boxed_3516_ = lean_unbox(v___x_3482_);
v___x_15441__boxed_3517_ = lean_unbox(v___x_3483_);
v_sz_boxed_3518_ = lean_unbox_usize(v_sz_3497_);
lean_dec(v_sz_3497_);
v___x_15450__boxed_3519_ = lean_unbox_usize(v___x_3498_);
lean_dec(v___x_3498_);
v_res_3520_ = l_Lean_mkCasesOnSameCtor___lam__3(v_motive_3479_, v___x_3480_, v___x_15439__boxed_3515_, v___x_15440__boxed_3516_, v___x_15441__boxed_3517_, v_ism1_x27_3484_, v_is_3485_, v___x_3486_, v___x_3487_, v___x_3488_, v___x_3489_, v_params_3490_, v___x_3491_, v___x_3492_, v_heq_3493_, v_val_3494_, v_tail_3495_, v_alts_3496_, v_sz_boxed_3518_, v___x_15450__boxed_3519_, v___x_3499_, v___x_3500_, v_declName_3501_, v_levelParams_3502_, v_numIndices_3503_, v___x_3504_, v___x_3505_, v_numParams_3506_, v_snd_3507_, v_ism2_x27_3508_, v_x_3509_, v___y_3510_, v___y_3511_, v___y_3512_, v___y_3513_);
lean_dec(v___y_3513_);
lean_dec_ref(v___y_3512_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec_ref(v_x_3509_);
lean_dec(v___x_3504_);
lean_dec(v_numIndices_3503_);
lean_dec_ref(v_val_3494_);
lean_dec_ref(v___x_3492_);
lean_dec_ref(v___x_3491_);
return v_res_3520_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4(lean_object* v_motive_3521_, lean_object* v___x_3522_, uint8_t v___x_3523_, uint8_t v___x_3524_, uint8_t v___x_3525_, lean_object* v_is_3526_, lean_object* v___x_3527_, lean_object* v___x_3528_, lean_object* v___x_3529_, lean_object* v___x_3530_, lean_object* v_params_3531_, lean_object* v___x_3532_, lean_object* v___x_3533_, lean_object* v_heq_3534_, lean_object* v_val_3535_, lean_object* v_tail_3536_, lean_object* v_alts_3537_, size_t v_sz_3538_, size_t v___x_3539_, lean_object* v___x_3540_, lean_object* v___x_3541_, lean_object* v_declName_3542_, lean_object* v_levelParams_3543_, lean_object* v_numIndices_3544_, lean_object* v___x_3545_, lean_object* v___x_3546_, lean_object* v_numParams_3547_, lean_object* v_snd_3548_, lean_object* v___x_3549_, lean_object* v___x_3550_, lean_object* v_ism1_x27_3551_, lean_object* v_x_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_){
_start:
{
lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___f_3563_; lean_object* v___x_3564_; 
v___x_3558_ = lean_box(v___x_3523_);
v___x_3559_ = lean_box(v___x_3524_);
v___x_3560_ = lean_box(v___x_3525_);
v___x_3561_ = lean_box_usize(v_sz_3538_);
v___x_3562_ = lean_box_usize(v___x_3539_);
v___f_3563_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__3___boxed), 36, 29);
lean_closure_set(v___f_3563_, 0, v_motive_3521_);
lean_closure_set(v___f_3563_, 1, v___x_3522_);
lean_closure_set(v___f_3563_, 2, v___x_3558_);
lean_closure_set(v___f_3563_, 3, v___x_3559_);
lean_closure_set(v___f_3563_, 4, v___x_3560_);
lean_closure_set(v___f_3563_, 5, v_ism1_x27_3551_);
lean_closure_set(v___f_3563_, 6, v_is_3526_);
lean_closure_set(v___f_3563_, 7, v___x_3527_);
lean_closure_set(v___f_3563_, 8, v___x_3528_);
lean_closure_set(v___f_3563_, 9, v___x_3529_);
lean_closure_set(v___f_3563_, 10, v___x_3530_);
lean_closure_set(v___f_3563_, 11, v_params_3531_);
lean_closure_set(v___f_3563_, 12, v___x_3532_);
lean_closure_set(v___f_3563_, 13, v___x_3533_);
lean_closure_set(v___f_3563_, 14, v_heq_3534_);
lean_closure_set(v___f_3563_, 15, v_val_3535_);
lean_closure_set(v___f_3563_, 16, v_tail_3536_);
lean_closure_set(v___f_3563_, 17, v_alts_3537_);
lean_closure_set(v___f_3563_, 18, v___x_3561_);
lean_closure_set(v___f_3563_, 19, v___x_3562_);
lean_closure_set(v___f_3563_, 20, v___x_3540_);
lean_closure_set(v___f_3563_, 21, v___x_3541_);
lean_closure_set(v___f_3563_, 22, v_declName_3542_);
lean_closure_set(v___f_3563_, 23, v_levelParams_3543_);
lean_closure_set(v___f_3563_, 24, v_numIndices_3544_);
lean_closure_set(v___f_3563_, 25, v___x_3545_);
lean_closure_set(v___f_3563_, 26, v___x_3546_);
lean_closure_set(v___f_3563_, 27, v_numParams_3547_);
lean_closure_set(v___f_3563_, 28, v_snd_3548_);
v___x_3564_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_3549_, v___x_3550_, v___f_3563_, v___x_3523_, v___x_3523_, v___y_3553_, v___y_3554_, v___y_3555_, v___y_3556_);
return v___x_3564_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4___boxed(lean_object** _args){
lean_object* v_motive_3565_ = _args[0];
lean_object* v___x_3566_ = _args[1];
lean_object* v___x_3567_ = _args[2];
lean_object* v___x_3568_ = _args[3];
lean_object* v___x_3569_ = _args[4];
lean_object* v_is_3570_ = _args[5];
lean_object* v___x_3571_ = _args[6];
lean_object* v___x_3572_ = _args[7];
lean_object* v___x_3573_ = _args[8];
lean_object* v___x_3574_ = _args[9];
lean_object* v_params_3575_ = _args[10];
lean_object* v___x_3576_ = _args[11];
lean_object* v___x_3577_ = _args[12];
lean_object* v_heq_3578_ = _args[13];
lean_object* v_val_3579_ = _args[14];
lean_object* v_tail_3580_ = _args[15];
lean_object* v_alts_3581_ = _args[16];
lean_object* v_sz_3582_ = _args[17];
lean_object* v___x_3583_ = _args[18];
lean_object* v___x_3584_ = _args[19];
lean_object* v___x_3585_ = _args[20];
lean_object* v_declName_3586_ = _args[21];
lean_object* v_levelParams_3587_ = _args[22];
lean_object* v_numIndices_3588_ = _args[23];
lean_object* v___x_3589_ = _args[24];
lean_object* v___x_3590_ = _args[25];
lean_object* v_numParams_3591_ = _args[26];
lean_object* v_snd_3592_ = _args[27];
lean_object* v___x_3593_ = _args[28];
lean_object* v___x_3594_ = _args[29];
lean_object* v_ism1_x27_3595_ = _args[30];
lean_object* v_x_3596_ = _args[31];
lean_object* v___y_3597_ = _args[32];
lean_object* v___y_3598_ = _args[33];
lean_object* v___y_3599_ = _args[34];
lean_object* v___y_3600_ = _args[35];
lean_object* v___y_3601_ = _args[36];
_start:
{
uint8_t v___x_15755__boxed_3602_; uint8_t v___x_15756__boxed_3603_; uint8_t v___x_15757__boxed_3604_; size_t v_sz_boxed_3605_; size_t v___x_15766__boxed_3606_; lean_object* v_res_3607_; 
v___x_15755__boxed_3602_ = lean_unbox(v___x_3567_);
v___x_15756__boxed_3603_ = lean_unbox(v___x_3568_);
v___x_15757__boxed_3604_ = lean_unbox(v___x_3569_);
v_sz_boxed_3605_ = lean_unbox_usize(v_sz_3582_);
lean_dec(v_sz_3582_);
v___x_15766__boxed_3606_ = lean_unbox_usize(v___x_3583_);
lean_dec(v___x_3583_);
v_res_3607_ = l_Lean_mkCasesOnSameCtor___lam__4(v_motive_3565_, v___x_3566_, v___x_15755__boxed_3602_, v___x_15756__boxed_3603_, v___x_15757__boxed_3604_, v_is_3570_, v___x_3571_, v___x_3572_, v___x_3573_, v___x_3574_, v_params_3575_, v___x_3576_, v___x_3577_, v_heq_3578_, v_val_3579_, v_tail_3580_, v_alts_3581_, v_sz_boxed_3605_, v___x_15766__boxed_3606_, v___x_3584_, v___x_3585_, v_declName_3586_, v_levelParams_3587_, v_numIndices_3588_, v___x_3589_, v___x_3590_, v_numParams_3591_, v_snd_3592_, v___x_3593_, v___x_3594_, v_ism1_x27_3595_, v_x_3596_, v___y_3597_, v___y_3598_, v___y_3599_, v___y_3600_);
lean_dec(v___y_3600_);
lean_dec_ref(v___y_3599_);
lean_dec(v___y_3598_);
lean_dec_ref(v___y_3597_);
lean_dec_ref(v_x_3596_);
return v_res_3607_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5(lean_object* v_numIndices_3608_, lean_object* v___x_3609_, lean_object* v_motive_3610_, lean_object* v___x_3611_, uint8_t v___x_3612_, uint8_t v___x_3613_, uint8_t v___x_3614_, lean_object* v_is_3615_, lean_object* v___x_3616_, lean_object* v___x_3617_, lean_object* v___x_3618_, lean_object* v___x_3619_, lean_object* v_params_3620_, lean_object* v___x_3621_, lean_object* v___x_3622_, lean_object* v_heq_3623_, lean_object* v_val_3624_, lean_object* v_tail_3625_, size_t v_sz_3626_, size_t v___x_3627_, lean_object* v___x_3628_, lean_object* v___x_3629_, lean_object* v_declName_3630_, lean_object* v_levelParams_3631_, lean_object* v___x_3632_, lean_object* v___x_3633_, lean_object* v_numParams_3634_, lean_object* v_snd_3635_, lean_object* v___x_3636_, lean_object* v_alts_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_){
_start:
{
lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___f_3650_; lean_object* v___x_3651_; 
v___x_3643_ = lean_nat_add(v_numIndices_3608_, v___x_3609_);
v___x_3644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3644_, 0, v___x_3643_);
v___x_3645_ = lean_box(v___x_3612_);
v___x_3646_ = lean_box(v___x_3613_);
v___x_3647_ = lean_box(v___x_3614_);
v___x_3648_ = lean_box_usize(v_sz_3626_);
v___x_3649_ = lean_box_usize(v___x_3627_);
lean_inc_ref(v___x_3644_);
lean_inc_ref(v___x_3636_);
v___f_3650_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__4___boxed), 37, 30);
lean_closure_set(v___f_3650_, 0, v_motive_3610_);
lean_closure_set(v___f_3650_, 1, v___x_3611_);
lean_closure_set(v___f_3650_, 2, v___x_3645_);
lean_closure_set(v___f_3650_, 3, v___x_3646_);
lean_closure_set(v___f_3650_, 4, v___x_3647_);
lean_closure_set(v___f_3650_, 5, v_is_3615_);
lean_closure_set(v___f_3650_, 6, v___x_3616_);
lean_closure_set(v___f_3650_, 7, v___x_3617_);
lean_closure_set(v___f_3650_, 8, v___x_3618_);
lean_closure_set(v___f_3650_, 9, v___x_3619_);
lean_closure_set(v___f_3650_, 10, v_params_3620_);
lean_closure_set(v___f_3650_, 11, v___x_3621_);
lean_closure_set(v___f_3650_, 12, v___x_3622_);
lean_closure_set(v___f_3650_, 13, v_heq_3623_);
lean_closure_set(v___f_3650_, 14, v_val_3624_);
lean_closure_set(v___f_3650_, 15, v_tail_3625_);
lean_closure_set(v___f_3650_, 16, v_alts_3637_);
lean_closure_set(v___f_3650_, 17, v___x_3648_);
lean_closure_set(v___f_3650_, 18, v___x_3649_);
lean_closure_set(v___f_3650_, 19, v___x_3628_);
lean_closure_set(v___f_3650_, 20, v___x_3629_);
lean_closure_set(v___f_3650_, 21, v_declName_3630_);
lean_closure_set(v___f_3650_, 22, v_levelParams_3631_);
lean_closure_set(v___f_3650_, 23, v_numIndices_3608_);
lean_closure_set(v___f_3650_, 24, v___x_3632_);
lean_closure_set(v___f_3650_, 25, v___x_3633_);
lean_closure_set(v___f_3650_, 26, v_numParams_3634_);
lean_closure_set(v___f_3650_, 27, v_snd_3635_);
lean_closure_set(v___f_3650_, 28, v___x_3636_);
lean_closure_set(v___f_3650_, 29, v___x_3644_);
v___x_3651_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_3636_, v___x_3644_, v___f_3650_, v___x_3612_, v___x_3612_, v___y_3638_, v___y_3639_, v___y_3640_, v___y_3641_);
return v___x_3651_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5___boxed(lean_object** _args){
lean_object* v_numIndices_3652_ = _args[0];
lean_object* v___x_3653_ = _args[1];
lean_object* v_motive_3654_ = _args[2];
lean_object* v___x_3655_ = _args[3];
lean_object* v___x_3656_ = _args[4];
lean_object* v___x_3657_ = _args[5];
lean_object* v___x_3658_ = _args[6];
lean_object* v_is_3659_ = _args[7];
lean_object* v___x_3660_ = _args[8];
lean_object* v___x_3661_ = _args[9];
lean_object* v___x_3662_ = _args[10];
lean_object* v___x_3663_ = _args[11];
lean_object* v_params_3664_ = _args[12];
lean_object* v___x_3665_ = _args[13];
lean_object* v___x_3666_ = _args[14];
lean_object* v_heq_3667_ = _args[15];
lean_object* v_val_3668_ = _args[16];
lean_object* v_tail_3669_ = _args[17];
lean_object* v_sz_3670_ = _args[18];
lean_object* v___x_3671_ = _args[19];
lean_object* v___x_3672_ = _args[20];
lean_object* v___x_3673_ = _args[21];
lean_object* v_declName_3674_ = _args[22];
lean_object* v_levelParams_3675_ = _args[23];
lean_object* v___x_3676_ = _args[24];
lean_object* v___x_3677_ = _args[25];
lean_object* v_numParams_3678_ = _args[26];
lean_object* v_snd_3679_ = _args[27];
lean_object* v___x_3680_ = _args[28];
lean_object* v_alts_3681_ = _args[29];
lean_object* v___y_3682_ = _args[30];
lean_object* v___y_3683_ = _args[31];
lean_object* v___y_3684_ = _args[32];
lean_object* v___y_3685_ = _args[33];
lean_object* v___y_3686_ = _args[34];
_start:
{
uint8_t v___x_15848__boxed_3687_; uint8_t v___x_15849__boxed_3688_; uint8_t v___x_15850__boxed_3689_; size_t v_sz_boxed_3690_; size_t v___x_15859__boxed_3691_; lean_object* v_res_3692_; 
v___x_15848__boxed_3687_ = lean_unbox(v___x_3656_);
v___x_15849__boxed_3688_ = lean_unbox(v___x_3657_);
v___x_15850__boxed_3689_ = lean_unbox(v___x_3658_);
v_sz_boxed_3690_ = lean_unbox_usize(v_sz_3670_);
lean_dec(v_sz_3670_);
v___x_15859__boxed_3691_ = lean_unbox_usize(v___x_3671_);
lean_dec(v___x_3671_);
v_res_3692_ = l_Lean_mkCasesOnSameCtor___lam__5(v_numIndices_3652_, v___x_3653_, v_motive_3654_, v___x_3655_, v___x_15848__boxed_3687_, v___x_15849__boxed_3688_, v___x_15850__boxed_3689_, v_is_3659_, v___x_3660_, v___x_3661_, v___x_3662_, v___x_3663_, v_params_3664_, v___x_3665_, v___x_3666_, v_heq_3667_, v_val_3668_, v_tail_3669_, v_sz_boxed_3690_, v___x_15859__boxed_3691_, v___x_3672_, v___x_3673_, v_declName_3674_, v_levelParams_3675_, v___x_3676_, v___x_3677_, v_numParams_3678_, v_snd_3679_, v___x_3680_, v_alts_3681_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_);
lean_dec(v___y_3685_);
lean_dec_ref(v___y_3684_);
lean_dec(v___y_3683_);
lean_dec_ref(v___y_3682_);
lean_dec(v___x_3653_);
return v_res_3692_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed(lean_object* v_acc_3693_, lean_object* v_declInfos_3694_, lean_object* v_k_3695_, lean_object* v_kind_3696_, lean_object* v_x_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_){
_start:
{
uint8_t v_kind_boxed_3703_; lean_object* v_res_3704_; 
v_kind_boxed_3703_ = lean_unbox(v_kind_3696_);
v_res_3704_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(v_acc_3693_, v_declInfos_3694_, v_k_3695_, v_kind_boxed_3703_, v_x_3697_, v___y_3698_, v___y_3699_, v___y_3700_, v___y_3701_);
lean_dec(v___y_3701_);
lean_dec_ref(v___y_3700_);
lean_dec(v___y_3699_);
lean_dec_ref(v___y_3698_);
return v_res_3704_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(lean_object* v_declInfos_3705_, lean_object* v_k_3706_, uint8_t v_kind_3707_, lean_object* v_acc_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_){
_start:
{
lean_object* v___x_3714_; lean_object* v_toApplicative_3715_; lean_object* v_toFunctor_3716_; lean_object* v_toSeq_3717_; lean_object* v_toSeqLeft_3718_; lean_object* v_toSeqRight_3719_; lean_object* v___f_3720_; lean_object* v___f_3721_; lean_object* v___f_3722_; lean_object* v___f_3723_; lean_object* v___x_3724_; lean_object* v___f_3725_; lean_object* v___f_3726_; lean_object* v___f_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v_toApplicative_3731_; lean_object* v___x_3733_; uint8_t v_isShared_3734_; uint8_t v_isSharedCheck_3789_; 
v___x_3714_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__1);
v_toApplicative_3715_ = lean_ctor_get(v___x_3714_, 0);
v_toFunctor_3716_ = lean_ctor_get(v_toApplicative_3715_, 0);
v_toSeq_3717_ = lean_ctor_get(v_toApplicative_3715_, 2);
v_toSeqLeft_3718_ = lean_ctor_get(v_toApplicative_3715_, 3);
v_toSeqRight_3719_ = lean_ctor_get(v_toApplicative_3715_, 4);
v___f_3720_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__2));
v___f_3721_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__3));
lean_inc_ref_n(v_toFunctor_3716_, 2);
v___f_3722_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3722_, 0, v_toFunctor_3716_);
v___f_3723_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3723_, 0, v_toFunctor_3716_);
v___x_3724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3724_, 0, v___f_3722_);
lean_ctor_set(v___x_3724_, 1, v___f_3723_);
lean_inc(v_toSeqRight_3719_);
v___f_3725_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3725_, 0, v_toSeqRight_3719_);
lean_inc(v_toSeqLeft_3718_);
v___f_3726_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3726_, 0, v_toSeqLeft_3718_);
lean_inc(v_toSeq_3717_);
v___f_3727_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3727_, 0, v_toSeq_3717_);
v___x_3728_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3728_, 0, v___x_3724_);
lean_ctor_set(v___x_3728_, 1, v___f_3720_);
lean_ctor_set(v___x_3728_, 2, v___f_3727_);
lean_ctor_set(v___x_3728_, 3, v___f_3726_);
lean_ctor_set(v___x_3728_, 4, v___f_3725_);
v___x_3729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3729_, 0, v___x_3728_);
lean_ctor_set(v___x_3729_, 1, v___f_3721_);
v___x_3730_ = l_StateRefT_x27_instMonad___redArg(v___x_3729_);
v_toApplicative_3731_ = lean_ctor_get(v___x_3730_, 0);
v_isSharedCheck_3789_ = !lean_is_exclusive(v___x_3730_);
if (v_isSharedCheck_3789_ == 0)
{
lean_object* v_unused_3790_; 
v_unused_3790_ = lean_ctor_get(v___x_3730_, 1);
lean_dec(v_unused_3790_);
v___x_3733_ = v___x_3730_;
v_isShared_3734_ = v_isSharedCheck_3789_;
goto v_resetjp_3732_;
}
else
{
lean_inc(v_toApplicative_3731_);
lean_dec(v___x_3730_);
v___x_3733_ = lean_box(0);
v_isShared_3734_ = v_isSharedCheck_3789_;
goto v_resetjp_3732_;
}
v_resetjp_3732_:
{
lean_object* v_toFunctor_3735_; lean_object* v_toSeq_3736_; lean_object* v_toSeqLeft_3737_; lean_object* v_toSeqRight_3738_; lean_object* v___x_3740_; uint8_t v_isShared_3741_; uint8_t v_isSharedCheck_3787_; 
v_toFunctor_3735_ = lean_ctor_get(v_toApplicative_3731_, 0);
v_toSeq_3736_ = lean_ctor_get(v_toApplicative_3731_, 2);
v_toSeqLeft_3737_ = lean_ctor_get(v_toApplicative_3731_, 3);
v_toSeqRight_3738_ = lean_ctor_get(v_toApplicative_3731_, 4);
v_isSharedCheck_3787_ = !lean_is_exclusive(v_toApplicative_3731_);
if (v_isSharedCheck_3787_ == 0)
{
lean_object* v_unused_3788_; 
v_unused_3788_ = lean_ctor_get(v_toApplicative_3731_, 1);
lean_dec(v_unused_3788_);
v___x_3740_ = v_toApplicative_3731_;
v_isShared_3741_ = v_isSharedCheck_3787_;
goto v_resetjp_3739_;
}
else
{
lean_inc(v_toSeqRight_3738_);
lean_inc(v_toSeqLeft_3737_);
lean_inc(v_toSeq_3736_);
lean_inc(v_toFunctor_3735_);
lean_dec(v_toApplicative_3731_);
v___x_3740_ = lean_box(0);
v_isShared_3741_ = v_isSharedCheck_3787_;
goto v_resetjp_3739_;
}
v_resetjp_3739_:
{
lean_object* v___f_3742_; lean_object* v___f_3743_; lean_object* v___f_3744_; lean_object* v___f_3745_; lean_object* v___x_3746_; lean_object* v___f_3747_; lean_object* v___f_3748_; lean_object* v___f_3749_; lean_object* v___x_3751_; 
v___f_3742_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__4));
v___f_3743_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___closed__5));
lean_inc_ref(v_toFunctor_3735_);
v___f_3744_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3744_, 0, v_toFunctor_3735_);
v___f_3745_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3745_, 0, v_toFunctor_3735_);
v___x_3746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3746_, 0, v___f_3744_);
lean_ctor_set(v___x_3746_, 1, v___f_3745_);
v___f_3747_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3747_, 0, v_toSeqRight_3738_);
v___f_3748_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3748_, 0, v_toSeqLeft_3737_);
v___f_3749_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3749_, 0, v_toSeq_3736_);
if (v_isShared_3741_ == 0)
{
lean_ctor_set(v___x_3740_, 4, v___f_3747_);
lean_ctor_set(v___x_3740_, 3, v___f_3748_);
lean_ctor_set(v___x_3740_, 2, v___f_3749_);
lean_ctor_set(v___x_3740_, 1, v___f_3742_);
lean_ctor_set(v___x_3740_, 0, v___x_3746_);
v___x_3751_ = v___x_3740_;
goto v_reusejp_3750_;
}
else
{
lean_object* v_reuseFailAlloc_3786_; 
v_reuseFailAlloc_3786_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3786_, 0, v___x_3746_);
lean_ctor_set(v_reuseFailAlloc_3786_, 1, v___f_3742_);
lean_ctor_set(v_reuseFailAlloc_3786_, 2, v___f_3749_);
lean_ctor_set(v_reuseFailAlloc_3786_, 3, v___f_3748_);
lean_ctor_set(v_reuseFailAlloc_3786_, 4, v___f_3747_);
v___x_3751_ = v_reuseFailAlloc_3786_;
goto v_reusejp_3750_;
}
v_reusejp_3750_:
{
lean_object* v___x_3753_; 
if (v_isShared_3734_ == 0)
{
lean_ctor_set(v___x_3733_, 1, v___f_3743_);
lean_ctor_set(v___x_3733_, 0, v___x_3751_);
v___x_3753_ = v___x_3733_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3785_; 
v_reuseFailAlloc_3785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3785_, 0, v___x_3751_);
lean_ctor_set(v_reuseFailAlloc_3785_, 1, v___f_3743_);
v___x_3753_ = v_reuseFailAlloc_3785_;
goto v_reusejp_3752_;
}
v_reusejp_3752_:
{
lean_object* v___x_3754_; lean_object* v___x_3755_; uint8_t v___x_3756_; 
v___x_3754_ = lean_array_get_size(v_acc_3708_);
v___x_3755_ = lean_array_get_size(v_declInfos_3705_);
v___x_3756_ = lean_nat_dec_lt(v___x_3754_, v___x_3755_);
if (v___x_3756_ == 0)
{
lean_object* v___x_3757_; 
lean_dec_ref(v___x_3753_);
lean_dec_ref(v_declInfos_3705_);
lean_inc(v___y_3712_);
lean_inc_ref(v___y_3711_);
lean_inc(v___y_3710_);
lean_inc_ref(v___y_3709_);
v___x_3757_ = lean_apply_6(v_k_3706_, v_acc_3708_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_, lean_box(0));
return v___x_3757_;
}
else
{
lean_object* v___x_3758_; uint8_t v___x_3759_; lean_object* v___x_3760_; lean_object* v___f_3761_; lean_object* v___f_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v_snd_3767_; lean_object* v_fst_3768_; lean_object* v_fst_3769_; lean_object* v_snd_3770_; lean_object* v___x_3771_; lean_object* v___f_3772_; lean_object* v___x_3773_; 
v___x_3758_ = lean_box(0);
v___x_3759_ = 0;
v___x_3760_ = l_Lean_instInhabitedExpr;
v___f_3761_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17_spec__24___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3761_, 0, v___x_3753_);
lean_closure_set(v___f_3761_, 1, v___x_3760_);
v___f_3762_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3762_, 0, v___f_3761_);
v___x_3763_ = lean_box(v___x_3759_);
v___x_3764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3764_, 0, v___x_3763_);
lean_ctor_set(v___x_3764_, 1, v___f_3762_);
v___x_3765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3765_, 0, v___x_3758_);
lean_ctor_set(v___x_3765_, 1, v___x_3764_);
v___x_3766_ = lean_array_get(v___x_3765_, v_declInfos_3705_, v___x_3754_);
lean_dec_ref_known(v___x_3765_, 2);
v_snd_3767_ = lean_ctor_get(v___x_3766_, 1);
lean_inc(v_snd_3767_);
v_fst_3768_ = lean_ctor_get(v___x_3766_, 0);
lean_inc(v_fst_3768_);
lean_dec(v___x_3766_);
v_fst_3769_ = lean_ctor_get(v_snd_3767_, 0);
lean_inc(v_fst_3769_);
v_snd_3770_ = lean_ctor_get(v_snd_3767_, 1);
lean_inc(v_snd_3770_);
lean_dec(v_snd_3767_);
v___x_3771_ = lean_box(v_kind_3707_);
lean_inc_ref(v_acc_3708_);
v___f_3772_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3772_, 0, v_acc_3708_);
lean_closure_set(v___f_3772_, 1, v_declInfos_3705_);
lean_closure_set(v___f_3772_, 2, v_k_3706_);
lean_closure_set(v___f_3772_, 3, v___x_3771_);
lean_inc(v___y_3712_);
lean_inc_ref(v___y_3711_);
lean_inc(v___y_3710_);
lean_inc_ref(v___y_3709_);
v___x_3773_ = lean_apply_6(v_snd_3770_, v_acc_3708_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_, lean_box(0));
if (lean_obj_tag(v___x_3773_) == 0)
{
lean_object* v_a_3774_; uint8_t v___x_3775_; lean_object* v___x_3776_; 
v_a_3774_ = lean_ctor_get(v___x_3773_, 0);
lean_inc(v_a_3774_);
lean_dec_ref_known(v___x_3773_, 1);
v___x_3775_ = lean_unbox(v_fst_3769_);
lean_dec(v_fst_3769_);
v___x_3776_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v_fst_3768_, v___x_3775_, v_a_3774_, v___f_3772_, v_kind_3707_, v___y_3709_, v___y_3710_, v___y_3711_, v___y_3712_);
return v___x_3776_;
}
else
{
lean_object* v_a_3777_; lean_object* v___x_3779_; uint8_t v_isShared_3780_; uint8_t v_isSharedCheck_3784_; 
lean_dec_ref(v___f_3772_);
lean_dec(v_fst_3769_);
lean_dec(v_fst_3768_);
v_a_3777_ = lean_ctor_get(v___x_3773_, 0);
v_isSharedCheck_3784_ = !lean_is_exclusive(v___x_3773_);
if (v_isSharedCheck_3784_ == 0)
{
v___x_3779_ = v___x_3773_;
v_isShared_3780_ = v_isSharedCheck_3784_;
goto v_resetjp_3778_;
}
else
{
lean_inc(v_a_3777_);
lean_dec(v___x_3773_);
v___x_3779_ = lean_box(0);
v_isShared_3780_ = v_isSharedCheck_3784_;
goto v_resetjp_3778_;
}
v_resetjp_3778_:
{
lean_object* v___x_3782_; 
if (v_isShared_3780_ == 0)
{
v___x_3782_ = v___x_3779_;
goto v_reusejp_3781_;
}
else
{
lean_object* v_reuseFailAlloc_3783_; 
v_reuseFailAlloc_3783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3783_, 0, v_a_3777_);
v___x_3782_ = v_reuseFailAlloc_3783_;
goto v_reusejp_3781_;
}
v_reusejp_3781_:
{
return v___x_3782_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(lean_object* v_acc_3791_, lean_object* v_declInfos_3792_, lean_object* v_k_3793_, uint8_t v_kind_3794_, lean_object* v_x_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_){
_start:
{
lean_object* v___x_3801_; lean_object* v___x_3802_; 
v___x_3801_ = lean_array_push(v_acc_3791_, v_x_3795_);
v___x_3802_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3792_, v_k_3793_, v_kind_3794_, v___x_3801_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_);
return v___x_3802_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___boxed(lean_object* v_declInfos_3803_, lean_object* v_k_3804_, lean_object* v_kind_3805_, lean_object* v_acc_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_){
_start:
{
uint8_t v_kind_boxed_3812_; lean_object* v_res_3813_; 
v_kind_boxed_3812_ = lean_unbox(v_kind_3805_);
v_res_3813_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3803_, v_k_3804_, v_kind_boxed_3812_, v_acc_3806_, v___y_3807_, v___y_3808_, v___y_3809_, v___y_3810_);
lean_dec(v___y_3810_);
lean_dec_ref(v___y_3809_);
lean_dec(v___y_3808_);
lean_dec_ref(v___y_3807_);
return v_res_3813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(lean_object* v_declInfos_3814_, lean_object* v_k_3815_, uint8_t v_kind_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_){
_start:
{
lean_object* v___x_3822_; lean_object* v___x_3823_; 
v___x_3822_ = ((lean_object*)(l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__17___closed__0));
v___x_3823_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3814_, v_k_3815_, v_kind_3816_, v___x_3822_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_);
return v___x_3823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5___boxed(lean_object* v_declInfos_3824_, lean_object* v_k_3825_, lean_object* v_kind_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_){
_start:
{
uint8_t v_kind_boxed_3832_; lean_object* v_res_3833_; 
v_kind_boxed_3832_ = lean_unbox(v_kind_3826_);
v_res_3833_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(v_declInfos_3824_, v_k_3825_, v_kind_boxed_3832_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_);
lean_dec(v___y_3830_);
lean_dec_ref(v___y_3829_);
lean_dec(v___y_3828_);
lean_dec_ref(v___y_3827_);
return v_res_3833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(lean_object* v_declInfos_3834_, lean_object* v_k_3835_, uint8_t v_kind_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_){
_start:
{
size_t v_sz_3842_; size_t v___x_3843_; lean_object* v___x_3844_; lean_object* v___x_3845_; 
v_sz_3842_ = lean_array_size(v_declInfos_3834_);
v___x_3843_ = ((size_t)0ULL);
v___x_3844_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__9_spec__16(v_sz_3842_, v___x_3843_, v_declInfos_3834_);
v___x_3845_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(v___x_3844_, v_k_3835_, v_kind_3836_, v___y_3837_, v___y_3838_, v___y_3839_, v___y_3840_);
return v___x_3845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4___boxed(lean_object* v_declInfos_3846_, lean_object* v_k_3847_, lean_object* v_kind_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_){
_start:
{
uint8_t v_kind_boxed_3854_; lean_object* v_res_3855_; 
v_kind_boxed_3854_ = lean_unbox(v_kind_3848_);
v_res_3855_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(v_declInfos_3846_, v_k_3847_, v_kind_boxed_3854_, v___y_3849_, v___y_3850_, v___y_3851_, v___y_3852_);
lean_dec(v___y_3852_);
lean_dec_ref(v___y_3851_);
lean_dec(v___y_3850_);
lean_dec_ref(v___y_3849_);
return v_res_3855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(lean_object* v_declInfos_3856_, lean_object* v_k_3857_, uint8_t v_kind_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_){
_start:
{
size_t v_sz_3864_; size_t v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; 
v_sz_3864_ = lean_array_size(v_declInfos_3856_);
v___x_3865_ = ((size_t)0ULL);
v___x_3866_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__7_spec__8(v_sz_3864_, v___x_3865_, v_declInfos_3856_);
v___x_3867_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(v___x_3866_, v_k_3857_, v_kind_3858_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_);
return v___x_3867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4___boxed(lean_object* v_declInfos_3868_, lean_object* v_k_3869_, lean_object* v_kind_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_, lean_object* v___y_3875_){
_start:
{
uint8_t v_kind_boxed_3876_; lean_object* v_res_3877_; 
v_kind_boxed_3876_ = lean_unbox(v_kind_3870_);
v_res_3877_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(v_declInfos_3868_, v_k_3869_, v_kind_boxed_3876_, v___y_3871_, v___y_3872_, v___y_3873_, v___y_3874_);
lean_dec(v___y_3874_);
lean_dec_ref(v___y_3873_);
lean_dec(v___y_3872_);
lean_dec_ref(v___y_3871_);
return v_res_3877_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; 
v___x_3880_ = lean_box(0);
v___x_3881_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0));
v___x_3882_ = l_Lean_mkConst(v___x_3881_, v___x_3880_);
return v___x_3882_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(lean_object* v___x_3883_, lean_object* v_v_3884_, lean_object* v___x_3885_, lean_object* v___x_3886_, lean_object* v___x_3887_, lean_object* v_motive_3888_, uint8_t v___x_3889_, uint8_t v___x_3890_, uint8_t v___x_3891_, lean_object* v_zs12_3892_, lean_object* v_is_3893_, lean_object* v_fields1_3894_, lean_object* v_fields2_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_){
_start:
{
lean_object* v___y_3902_; lean_object* v___y_3903_; lean_object* v_e_3911_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; 
lean_inc_ref(v___x_3887_);
v___x_3921_ = l_Lean_mkAppN(v___x_3887_, v_fields1_3894_);
v___x_3922_ = l_Lean_mkAppN(v___x_3887_, v_fields2_3895_);
lean_inc(v___x_3885_);
v___x_3923_ = l_Lean_mkNatLit(v___x_3885_);
v___x_3924_ = l_Lean_Meta_mkEqRefl(v___x_3923_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_);
if (lean_obj_tag(v___x_3924_) == 0)
{
lean_object* v_a_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; 
v_a_3925_ = lean_ctor_get(v___x_3924_, 0);
lean_inc(v_a_3925_);
lean_dec_ref_known(v___x_3924_, 1);
v___x_3926_ = lean_unsigned_to_nat(3u);
v___x_3927_ = lean_mk_empty_array_with_capacity(v___x_3926_);
v___x_3928_ = lean_array_push(v___x_3927_, v___x_3921_);
v___x_3929_ = lean_array_push(v___x_3928_, v___x_3922_);
v___x_3930_ = lean_array_push(v___x_3929_, v_a_3925_);
v___x_3931_ = l_Array_append___redArg(v_is_3893_, v___x_3930_);
lean_dec_ref(v___x_3930_);
v___x_3932_ = l_Lean_mkAppN(v_motive_3888_, v___x_3931_);
lean_dec_ref(v___x_3931_);
v___x_3933_ = l_Lean_Meta_mkForallFVars(v_zs12_3892_, v___x_3932_, v___x_3889_, v___x_3890_, v___x_3890_, v___x_3891_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_);
if (lean_obj_tag(v___x_3933_) == 0)
{
lean_object* v_a_3934_; lean_object* v___x_3935_; uint8_t v___x_3936_; 
v_a_3934_ = lean_ctor_get(v___x_3933_, 0);
lean_inc(v_a_3934_);
lean_dec_ref_known(v___x_3933_, 1);
v___x_3935_ = lean_array_get_size(v_zs12_3892_);
v___x_3936_ = lean_nat_dec_eq(v___x_3935_, v___x_3883_);
if (v___x_3936_ == 0)
{
v_e_3911_ = v_a_3934_;
goto v___jp_3910_;
}
else
{
lean_object* v___x_3937_; lean_object* v___x_3938_; 
v___x_3937_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1);
v___x_3938_ = l_Lean_mkArrow(v___x_3937_, v_a_3934_, v___y_3898_, v___y_3899_);
if (lean_obj_tag(v___x_3938_) == 0)
{
lean_object* v_a_3939_; 
v_a_3939_ = lean_ctor_get(v___x_3938_, 0);
lean_inc(v_a_3939_);
lean_dec_ref_known(v___x_3938_, 1);
v_e_3911_ = v_a_3939_;
goto v___jp_3910_;
}
else
{
lean_object* v_a_3940_; lean_object* v___x_3942_; uint8_t v_isShared_3943_; uint8_t v_isSharedCheck_3947_; 
lean_dec(v___x_3885_);
lean_dec(v_v_3884_);
lean_dec(v___x_3883_);
v_a_3940_ = lean_ctor_get(v___x_3938_, 0);
v_isSharedCheck_3947_ = !lean_is_exclusive(v___x_3938_);
if (v_isSharedCheck_3947_ == 0)
{
v___x_3942_ = v___x_3938_;
v_isShared_3943_ = v_isSharedCheck_3947_;
goto v_resetjp_3941_;
}
else
{
lean_inc(v_a_3940_);
lean_dec(v___x_3938_);
v___x_3942_ = lean_box(0);
v_isShared_3943_ = v_isSharedCheck_3947_;
goto v_resetjp_3941_;
}
v_resetjp_3941_:
{
lean_object* v___x_3945_; 
if (v_isShared_3943_ == 0)
{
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
return v___x_3945_;
}
}
}
}
}
else
{
lean_object* v_a_3948_; lean_object* v___x_3950_; uint8_t v_isShared_3951_; uint8_t v_isSharedCheck_3955_; 
lean_dec(v___x_3885_);
lean_dec(v_v_3884_);
lean_dec(v___x_3883_);
v_a_3948_ = lean_ctor_get(v___x_3933_, 0);
v_isSharedCheck_3955_ = !lean_is_exclusive(v___x_3933_);
if (v_isSharedCheck_3955_ == 0)
{
v___x_3950_ = v___x_3933_;
v_isShared_3951_ = v_isSharedCheck_3955_;
goto v_resetjp_3949_;
}
else
{
lean_inc(v_a_3948_);
lean_dec(v___x_3933_);
v___x_3950_ = lean_box(0);
v_isShared_3951_ = v_isSharedCheck_3955_;
goto v_resetjp_3949_;
}
v_resetjp_3949_:
{
lean_object* v___x_3953_; 
if (v_isShared_3951_ == 0)
{
v___x_3953_ = v___x_3950_;
goto v_reusejp_3952_;
}
else
{
lean_object* v_reuseFailAlloc_3954_; 
v_reuseFailAlloc_3954_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3954_, 0, v_a_3948_);
v___x_3953_ = v_reuseFailAlloc_3954_;
goto v_reusejp_3952_;
}
v_reusejp_3952_:
{
return v___x_3953_;
}
}
}
}
else
{
lean_object* v_a_3956_; lean_object* v___x_3958_; uint8_t v_isShared_3959_; uint8_t v_isSharedCheck_3963_; 
lean_dec_ref(v___x_3922_);
lean_dec_ref(v___x_3921_);
lean_dec_ref(v_is_3893_);
lean_dec_ref(v_motive_3888_);
lean_dec(v___x_3885_);
lean_dec(v_v_3884_);
lean_dec(v___x_3883_);
v_a_3956_ = lean_ctor_get(v___x_3924_, 0);
v_isSharedCheck_3963_ = !lean_is_exclusive(v___x_3924_);
if (v_isSharedCheck_3963_ == 0)
{
v___x_3958_ = v___x_3924_;
v_isShared_3959_ = v_isSharedCheck_3963_;
goto v_resetjp_3957_;
}
else
{
lean_inc(v_a_3956_);
lean_dec(v___x_3924_);
v___x_3958_ = lean_box(0);
v_isShared_3959_ = v_isSharedCheck_3963_;
goto v_resetjp_3957_;
}
v_resetjp_3957_:
{
lean_object* v___x_3961_; 
if (v_isShared_3959_ == 0)
{
v___x_3961_ = v___x_3958_;
goto v_reusejp_3960_;
}
else
{
lean_object* v_reuseFailAlloc_3962_; 
v_reuseFailAlloc_3962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3962_, 0, v_a_3956_);
v___x_3961_ = v_reuseFailAlloc_3962_;
goto v_reusejp_3960_;
}
v_reusejp_3960_:
{
return v___x_3961_;
}
}
}
v___jp_3901_:
{
lean_object* v___x_3904_; uint8_t v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; 
v___x_3904_ = lean_array_get_size(v_zs12_3892_);
v___x_3905_ = lean_nat_dec_eq(v___x_3904_, v___x_3883_);
v___x_3906_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3906_, 0, v___x_3904_);
lean_ctor_set(v___x_3906_, 1, v___x_3883_);
lean_ctor_set_uint8(v___x_3906_, sizeof(void*)*2, v___x_3905_);
v___x_3907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3907_, 0, v___y_3903_);
lean_ctor_set(v___x_3907_, 1, v___y_3902_);
v___x_3908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3908_, 0, v___x_3907_);
lean_ctor_set(v___x_3908_, 1, v___x_3906_);
v___x_3909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3909_, 0, v___x_3908_);
return v___x_3909_;
}
v___jp_3910_:
{
if (lean_obj_tag(v_v_3884_) == 1)
{
lean_object* v_str_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; 
lean_dec(v___x_3885_);
v_str_3912_ = lean_ctor_get(v_v_3884_, 1);
lean_inc_ref(v_str_3912_);
lean_dec_ref_known(v_v_3884_, 2);
v___x_3913_ = lean_box(0);
v___x_3914_ = l_Lean_Name_str___override(v___x_3913_, v_str_3912_);
v___y_3902_ = v_e_3911_;
v___y_3903_ = v___x_3914_;
goto v___jp_3901_;
}
else
{
lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; lean_object* v___x_3920_; 
lean_dec(v_v_3884_);
v___x_3915_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___closed__0));
v___x_3916_ = lean_nat_add(v___x_3885_, v___x_3886_);
lean_dec(v___x_3885_);
v___x_3917_ = l_Nat_reprFast(v___x_3916_);
lean_dec(v___x_3916_);
v___x_3918_ = lean_string_append(v___x_3915_, v___x_3917_);
lean_dec_ref(v___x_3917_);
v___x_3919_ = lean_box(0);
v___x_3920_ = l_Lean_Name_str___override(v___x_3919_, v___x_3918_);
v___y_3902_ = v_e_3911_;
v___y_3903_ = v___x_3920_;
goto v___jp_3901_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_3964_ = _args[0];
lean_object* v_v_3965_ = _args[1];
lean_object* v___x_3966_ = _args[2];
lean_object* v___x_3967_ = _args[3];
lean_object* v___x_3968_ = _args[4];
lean_object* v_motive_3969_ = _args[5];
lean_object* v___x_3970_ = _args[6];
lean_object* v___x_3971_ = _args[7];
lean_object* v___x_3972_ = _args[8];
lean_object* v_zs12_3973_ = _args[9];
lean_object* v_is_3974_ = _args[10];
lean_object* v_fields1_3975_ = _args[11];
lean_object* v_fields2_3976_ = _args[12];
lean_object* v___y_3977_ = _args[13];
lean_object* v___y_3978_ = _args[14];
lean_object* v___y_3979_ = _args[15];
lean_object* v___y_3980_ = _args[16];
lean_object* v___y_3981_ = _args[17];
_start:
{
uint8_t v___x_16195__boxed_3982_; uint8_t v___x_16196__boxed_3983_; uint8_t v___x_16197__boxed_3984_; lean_object* v_res_3985_; 
v___x_16195__boxed_3982_ = lean_unbox(v___x_3970_);
v___x_16196__boxed_3983_ = lean_unbox(v___x_3971_);
v___x_16197__boxed_3984_ = lean_unbox(v___x_3972_);
v_res_3985_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(v___x_3964_, v_v_3965_, v___x_3966_, v___x_3967_, v___x_3968_, v_motive_3969_, v___x_16195__boxed_3982_, v___x_16196__boxed_3983_, v___x_16197__boxed_3984_, v_zs12_3973_, v_is_3974_, v_fields1_3975_, v_fields2_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_);
lean_dec(v___y_3980_);
lean_dec_ref(v___y_3979_);
lean_dec(v___y_3978_);
lean_dec_ref(v___y_3977_);
lean_dec_ref(v_fields2_3976_);
lean_dec_ref(v_fields1_3975_);
lean_dec_ref(v_zs12_3973_);
lean_dec(v___x_3967_);
return v_res_3985_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(lean_object* v_tail_3986_, lean_object* v_params_3987_, lean_object* v_motive_3988_, size_t v_sz_3989_, size_t v_i_3990_, lean_object* v_bs_3991_, lean_object* v___y_3992_, lean_object* v___y_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_){
_start:
{
uint8_t v___x_3997_; 
v___x_3997_ = lean_usize_dec_lt(v_i_3990_, v_sz_3989_);
if (v___x_3997_ == 0)
{
lean_object* v___x_3998_; 
lean_dec_ref(v_motive_3988_);
lean_dec(v_tail_3986_);
v___x_3998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3998_, 0, v_bs_3991_);
return v___x_3998_;
}
else
{
lean_object* v___x_3999_; lean_object* v___x_4000_; uint8_t v___x_4001_; uint8_t v___x_4002_; lean_object* v_v_4003_; lean_object* v_bs_x27_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___f_4011_; lean_object* v___x_4012_; 
v___x_3999_ = lean_unsigned_to_nat(0u);
v___x_4000_ = lean_unsigned_to_nat(1u);
v___x_4001_ = 0;
v___x_4002_ = 1;
v_v_4003_ = lean_array_uget(v_bs_3991_, v_i_3990_);
v_bs_x27_4004_ = lean_array_uset(v_bs_3991_, v_i_3990_, v___x_3999_);
v___x_4005_ = lean_usize_to_nat(v_i_3990_);
lean_inc(v_tail_3986_);
lean_inc(v_v_4003_);
v___x_4006_ = l_Lean_mkConst(v_v_4003_, v_tail_3986_);
v___x_4007_ = l_Lean_mkAppN(v___x_4006_, v_params_3987_);
v___x_4008_ = lean_box(v___x_4001_);
v___x_4009_ = lean_box(v___x_3997_);
v___x_4010_ = lean_box(v___x_4002_);
lean_inc_ref(v_motive_3988_);
lean_inc_ref(v___x_4007_);
v___f_4011_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed), 18, 9);
lean_closure_set(v___f_4011_, 0, v___x_3999_);
lean_closure_set(v___f_4011_, 1, v_v_4003_);
lean_closure_set(v___f_4011_, 2, v___x_4005_);
lean_closure_set(v___f_4011_, 3, v___x_4000_);
lean_closure_set(v___f_4011_, 4, v___x_4007_);
lean_closure_set(v___f_4011_, 5, v_motive_3988_);
lean_closure_set(v___f_4011_, 6, v___x_4008_);
lean_closure_set(v___f_4011_, 7, v___x_4009_);
lean_closure_set(v___f_4011_, 8, v___x_4010_);
v___x_4012_ = l_Lean_Meta_withSharedCtorIndices___redArg(v___x_4007_, v___f_4011_, v___y_3992_, v___y_3993_, v___y_3994_, v___y_3995_);
if (lean_obj_tag(v___x_4012_) == 0)
{
lean_object* v_a_4013_; size_t v___x_4014_; size_t v___x_4015_; lean_object* v___x_4016_; 
v_a_4013_ = lean_ctor_get(v___x_4012_, 0);
lean_inc(v_a_4013_);
lean_dec_ref_known(v___x_4012_, 1);
v___x_4014_ = ((size_t)1ULL);
v___x_4015_ = lean_usize_add(v_i_3990_, v___x_4014_);
v___x_4016_ = lean_array_uset(v_bs_x27_4004_, v_i_3990_, v_a_4013_);
v_i_3990_ = v___x_4015_;
v_bs_3991_ = v___x_4016_;
goto _start;
}
else
{
lean_object* v_a_4018_; lean_object* v___x_4020_; uint8_t v_isShared_4021_; uint8_t v_isSharedCheck_4025_; 
lean_dec_ref(v_bs_x27_4004_);
lean_dec_ref(v_motive_3988_);
lean_dec(v_tail_3986_);
v_a_4018_ = lean_ctor_get(v___x_4012_, 0);
v_isSharedCheck_4025_ = !lean_is_exclusive(v___x_4012_);
if (v_isSharedCheck_4025_ == 0)
{
v___x_4020_ = v___x_4012_;
v_isShared_4021_ = v_isSharedCheck_4025_;
goto v_resetjp_4019_;
}
else
{
lean_inc(v_a_4018_);
lean_dec(v___x_4012_);
v___x_4020_ = lean_box(0);
v_isShared_4021_ = v_isSharedCheck_4025_;
goto v_resetjp_4019_;
}
v_resetjp_4019_:
{
lean_object* v___x_4023_; 
if (v_isShared_4021_ == 0)
{
v___x_4023_ = v___x_4020_;
goto v_reusejp_4022_;
}
else
{
lean_object* v_reuseFailAlloc_4024_; 
v_reuseFailAlloc_4024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4024_, 0, v_a_4018_);
v___x_4023_ = v_reuseFailAlloc_4024_;
goto v_reusejp_4022_;
}
v_reusejp_4022_:
{
return v___x_4023_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___boxed(lean_object* v_tail_4026_, lean_object* v_params_4027_, lean_object* v_motive_4028_, lean_object* v_sz_4029_, lean_object* v_i_4030_, lean_object* v_bs_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_){
_start:
{
size_t v_sz_boxed_4037_; size_t v_i_boxed_4038_; lean_object* v_res_4039_; 
v_sz_boxed_4037_ = lean_unbox_usize(v_sz_4029_);
lean_dec(v_sz_4029_);
v_i_boxed_4038_ = lean_unbox_usize(v_i_4030_);
lean_dec(v_i_4030_);
v_res_4039_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4026_, v_params_4027_, v_motive_4028_, v_sz_boxed_4037_, v_i_boxed_4038_, v_bs_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_);
lean_dec(v___y_4035_);
lean_dec_ref(v___y_4034_);
lean_dec(v___y_4033_);
lean_dec_ref(v___y_4032_);
lean_dec_ref(v_params_4027_);
return v_res_4039_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6(lean_object* v_ctors_4042_, lean_object* v_tail_4043_, lean_object* v_params_4044_, lean_object* v_numIndices_4045_, lean_object* v___x_4046_, lean_object* v___x_4047_, uint8_t v___x_4048_, uint8_t v___x_4049_, uint8_t v___x_4050_, lean_object* v_is_4051_, lean_object* v___x_4052_, lean_object* v___x_4053_, lean_object* v___x_4054_, lean_object* v___x_4055_, lean_object* v___x_4056_, lean_object* v___x_4057_, lean_object* v_heq_4058_, lean_object* v_val_4059_, lean_object* v___x_4060_, lean_object* v_declName_4061_, lean_object* v_levelParams_4062_, lean_object* v___x_4063_, lean_object* v___x_4064_, lean_object* v_numParams_4065_, lean_object* v___x_4066_, lean_object* v_motive_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_, lean_object* v___y_4070_, lean_object* v___y_4071_){
_start:
{
lean_object* v___x_4073_; size_t v_sz_4074_; size_t v___x_4075_; lean_object* v___x_4076_; 
v___x_4073_ = lean_array_mk(v_ctors_4042_);
v_sz_4074_ = lean_array_size(v___x_4073_);
v___x_4075_ = ((size_t)0ULL);
lean_inc_ref(v___x_4073_);
lean_inc_ref(v_motive_4067_);
lean_inc(v_tail_4043_);
v___x_4076_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4043_, v_params_4044_, v_motive_4067_, v_sz_4074_, v___x_4075_, v___x_4073_, v___y_4068_, v___y_4069_, v___y_4070_, v___y_4071_);
if (lean_obj_tag(v___x_4076_) == 0)
{
lean_object* v_a_4077_; lean_object* v___x_4078_; lean_object* v_fst_4079_; lean_object* v_snd_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; lean_object* v___f_4086_; uint8_t v___x_4087_; lean_object* v___x_4088_; 
v_a_4077_ = lean_ctor_get(v___x_4076_, 0);
lean_inc(v_a_4077_);
lean_dec_ref_known(v___x_4076_, 1);
v___x_4078_ = l_Array_unzip___redArg(v_a_4077_);
lean_dec(v_a_4077_);
v_fst_4079_ = lean_ctor_get(v___x_4078_, 0);
lean_inc(v_fst_4079_);
v_snd_4080_ = lean_ctor_get(v___x_4078_, 1);
lean_inc(v_snd_4080_);
lean_dec_ref(v___x_4078_);
v___x_4081_ = lean_box(v___x_4048_);
v___x_4082_ = lean_box(v___x_4049_);
v___x_4083_ = lean_box(v___x_4050_);
v___x_4084_ = lean_box_usize(v_sz_4074_);
v___x_4085_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1));
v___f_4086_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__5___boxed), 35, 29);
lean_closure_set(v___f_4086_, 0, v_numIndices_4045_);
lean_closure_set(v___f_4086_, 1, v___x_4046_);
lean_closure_set(v___f_4086_, 2, v_motive_4067_);
lean_closure_set(v___f_4086_, 3, v___x_4047_);
lean_closure_set(v___f_4086_, 4, v___x_4081_);
lean_closure_set(v___f_4086_, 5, v___x_4082_);
lean_closure_set(v___f_4086_, 6, v___x_4083_);
lean_closure_set(v___f_4086_, 7, v_is_4051_);
lean_closure_set(v___f_4086_, 8, v___x_4052_);
lean_closure_set(v___f_4086_, 9, v___x_4053_);
lean_closure_set(v___f_4086_, 10, v___x_4054_);
lean_closure_set(v___f_4086_, 11, v___x_4055_);
lean_closure_set(v___f_4086_, 12, v_params_4044_);
lean_closure_set(v___f_4086_, 13, v___x_4056_);
lean_closure_set(v___f_4086_, 14, v___x_4057_);
lean_closure_set(v___f_4086_, 15, v_heq_4058_);
lean_closure_set(v___f_4086_, 16, v_val_4059_);
lean_closure_set(v___f_4086_, 17, v_tail_4043_);
lean_closure_set(v___f_4086_, 18, v___x_4084_);
lean_closure_set(v___f_4086_, 19, v___x_4085_);
lean_closure_set(v___f_4086_, 20, v___x_4073_);
lean_closure_set(v___f_4086_, 21, v___x_4060_);
lean_closure_set(v___f_4086_, 22, v_declName_4061_);
lean_closure_set(v___f_4086_, 23, v_levelParams_4062_);
lean_closure_set(v___f_4086_, 24, v___x_4063_);
lean_closure_set(v___f_4086_, 25, v___x_4064_);
lean_closure_set(v___f_4086_, 26, v_numParams_4065_);
lean_closure_set(v___f_4086_, 27, v_snd_4080_);
lean_closure_set(v___f_4086_, 28, v___x_4066_);
v___x_4087_ = 0;
v___x_4088_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(v_fst_4079_, v___f_4086_, v___x_4087_, v___y_4068_, v___y_4069_, v___y_4070_, v___y_4071_);
return v___x_4088_;
}
else
{
lean_object* v_a_4089_; lean_object* v___x_4091_; uint8_t v_isShared_4092_; uint8_t v_isSharedCheck_4096_; 
lean_dec_ref(v___x_4073_);
lean_dec_ref(v_motive_4067_);
lean_dec_ref(v___x_4066_);
lean_dec(v_numParams_4065_);
lean_dec(v___x_4064_);
lean_dec(v___x_4063_);
lean_dec(v_levelParams_4062_);
lean_dec(v_declName_4061_);
lean_dec_ref(v___x_4060_);
lean_dec_ref(v_val_4059_);
lean_dec_ref(v_heq_4058_);
lean_dec_ref(v___x_4057_);
lean_dec_ref(v___x_4056_);
lean_dec(v___x_4055_);
lean_dec(v___x_4054_);
lean_dec_ref(v___x_4053_);
lean_dec_ref(v___x_4052_);
lean_dec_ref(v_is_4051_);
lean_dec_ref(v___x_4047_);
lean_dec(v___x_4046_);
lean_dec(v_numIndices_4045_);
lean_dec_ref(v_params_4044_);
lean_dec(v_tail_4043_);
v_a_4089_ = lean_ctor_get(v___x_4076_, 0);
v_isSharedCheck_4096_ = !lean_is_exclusive(v___x_4076_);
if (v_isSharedCheck_4096_ == 0)
{
v___x_4091_ = v___x_4076_;
v_isShared_4092_ = v_isSharedCheck_4096_;
goto v_resetjp_4090_;
}
else
{
lean_inc(v_a_4089_);
lean_dec(v___x_4076_);
v___x_4091_ = lean_box(0);
v_isShared_4092_ = v_isSharedCheck_4096_;
goto v_resetjp_4090_;
}
v_resetjp_4090_:
{
lean_object* v___x_4094_; 
if (v_isShared_4092_ == 0)
{
v___x_4094_ = v___x_4091_;
goto v_reusejp_4093_;
}
else
{
lean_object* v_reuseFailAlloc_4095_; 
v_reuseFailAlloc_4095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4095_, 0, v_a_4089_);
v___x_4094_ = v_reuseFailAlloc_4095_;
goto v_reusejp_4093_;
}
v_reusejp_4093_:
{
return v___x_4094_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6___boxed(lean_object** _args){
lean_object* v_ctors_4097_ = _args[0];
lean_object* v_tail_4098_ = _args[1];
lean_object* v_params_4099_ = _args[2];
lean_object* v_numIndices_4100_ = _args[3];
lean_object* v___x_4101_ = _args[4];
lean_object* v___x_4102_ = _args[5];
lean_object* v___x_4103_ = _args[6];
lean_object* v___x_4104_ = _args[7];
lean_object* v___x_4105_ = _args[8];
lean_object* v_is_4106_ = _args[9];
lean_object* v___x_4107_ = _args[10];
lean_object* v___x_4108_ = _args[11];
lean_object* v___x_4109_ = _args[12];
lean_object* v___x_4110_ = _args[13];
lean_object* v___x_4111_ = _args[14];
lean_object* v___x_4112_ = _args[15];
lean_object* v_heq_4113_ = _args[16];
lean_object* v_val_4114_ = _args[17];
lean_object* v___x_4115_ = _args[18];
lean_object* v_declName_4116_ = _args[19];
lean_object* v_levelParams_4117_ = _args[20];
lean_object* v___x_4118_ = _args[21];
lean_object* v___x_4119_ = _args[22];
lean_object* v_numParams_4120_ = _args[23];
lean_object* v___x_4121_ = _args[24];
lean_object* v_motive_4122_ = _args[25];
lean_object* v___y_4123_ = _args[26];
lean_object* v___y_4124_ = _args[27];
lean_object* v___y_4125_ = _args[28];
lean_object* v___y_4126_ = _args[29];
lean_object* v___y_4127_ = _args[30];
_start:
{
uint8_t v___x_16432__boxed_4128_; uint8_t v___x_16433__boxed_4129_; uint8_t v___x_16434__boxed_4130_; lean_object* v_res_4131_; 
v___x_16432__boxed_4128_ = lean_unbox(v___x_4103_);
v___x_16433__boxed_4129_ = lean_unbox(v___x_4104_);
v___x_16434__boxed_4130_ = lean_unbox(v___x_4105_);
v_res_4131_ = l_Lean_mkCasesOnSameCtor___lam__6(v_ctors_4097_, v_tail_4098_, v_params_4099_, v_numIndices_4100_, v___x_4101_, v___x_4102_, v___x_16432__boxed_4128_, v___x_16433__boxed_4129_, v___x_16434__boxed_4130_, v_is_4106_, v___x_4107_, v___x_4108_, v___x_4109_, v___x_4110_, v___x_4111_, v___x_4112_, v_heq_4113_, v_val_4114_, v___x_4115_, v_declName_4116_, v_levelParams_4117_, v___x_4118_, v___x_4119_, v_numParams_4120_, v___x_4121_, v_motive_4122_, v___y_4123_, v___y_4124_, v___y_4125_, v___y_4126_);
lean_dec(v___y_4126_);
lean_dec_ref(v___y_4125_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
return v_res_4131_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7(lean_object* v___x_4132_, lean_object* v___x_4133_, lean_object* v_is_4134_, lean_object* v_head_4135_, lean_object* v_ctors_4136_, lean_object* v_tail_4137_, lean_object* v_params_4138_, lean_object* v_numIndices_4139_, lean_object* v___x_4140_, lean_object* v___x_4141_, lean_object* v___x_4142_, lean_object* v___x_4143_, lean_object* v___x_4144_, lean_object* v_val_4145_, lean_object* v___x_4146_, lean_object* v_declName_4147_, lean_object* v_levelParams_4148_, lean_object* v___x_4149_, lean_object* v_numParams_4150_, lean_object* v___x_4151_, lean_object* v_heq_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_){
_start:
{
lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___x_4164_; uint8_t v___x_4165_; uint8_t v___x_4166_; uint8_t v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v___f_4171_; lean_object* v___x_4172_; 
v___x_4158_ = lean_unsigned_to_nat(3u);
v___x_4159_ = lean_mk_empty_array_with_capacity(v___x_4158_);
lean_inc_ref(v___x_4132_);
v___x_4160_ = lean_array_push(v___x_4159_, v___x_4132_);
lean_inc_ref(v___x_4133_);
v___x_4161_ = lean_array_push(v___x_4160_, v___x_4133_);
lean_inc_ref(v_heq_4152_);
v___x_4162_ = lean_array_push(v___x_4161_, v_heq_4152_);
lean_inc_ref(v_is_4134_);
v___x_4163_ = l_Array_append___redArg(v_is_4134_, v___x_4162_);
lean_dec_ref(v___x_4162_);
v___x_4164_ = l_Lean_mkSort(v_head_4135_);
v___x_4165_ = 0;
v___x_4166_ = 1;
v___x_4167_ = 1;
v___x_4168_ = lean_box(v___x_4165_);
v___x_4169_ = lean_box(v___x_4166_);
v___x_4170_ = lean_box(v___x_4167_);
lean_inc_ref(v___x_4163_);
v___f_4171_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__6___boxed), 31, 25);
lean_closure_set(v___f_4171_, 0, v_ctors_4136_);
lean_closure_set(v___f_4171_, 1, v_tail_4137_);
lean_closure_set(v___f_4171_, 2, v_params_4138_);
lean_closure_set(v___f_4171_, 3, v_numIndices_4139_);
lean_closure_set(v___f_4171_, 4, v___x_4140_);
lean_closure_set(v___f_4171_, 5, v___x_4163_);
lean_closure_set(v___f_4171_, 6, v___x_4168_);
lean_closure_set(v___f_4171_, 7, v___x_4169_);
lean_closure_set(v___f_4171_, 8, v___x_4170_);
lean_closure_set(v___f_4171_, 9, v_is_4134_);
lean_closure_set(v___f_4171_, 10, v___x_4133_);
lean_closure_set(v___f_4171_, 11, v___x_4132_);
lean_closure_set(v___f_4171_, 12, v___x_4141_);
lean_closure_set(v___f_4171_, 13, v___x_4142_);
lean_closure_set(v___f_4171_, 14, v___x_4143_);
lean_closure_set(v___f_4171_, 15, v___x_4144_);
lean_closure_set(v___f_4171_, 16, v_heq_4152_);
lean_closure_set(v___f_4171_, 17, v_val_4145_);
lean_closure_set(v___f_4171_, 18, v___x_4146_);
lean_closure_set(v___f_4171_, 19, v_declName_4147_);
lean_closure_set(v___f_4171_, 20, v_levelParams_4148_);
lean_closure_set(v___f_4171_, 21, v___x_4158_);
lean_closure_set(v___f_4171_, 22, v___x_4149_);
lean_closure_set(v___f_4171_, 23, v_numParams_4150_);
lean_closure_set(v___f_4171_, 24, v___x_4151_);
v___x_4172_ = l_Lean_Meta_mkForallFVars(v___x_4163_, v___x_4164_, v___x_4165_, v___x_4166_, v___x_4166_, v___x_4167_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_);
lean_dec_ref(v___x_4163_);
if (lean_obj_tag(v___x_4172_) == 0)
{
lean_object* v_a_4173_; lean_object* v___x_4174_; uint8_t v___x_4175_; lean_object* v___x_4176_; 
v_a_4173_ = lean_ctor_get(v___x_4172_, 0);
lean_inc(v_a_4173_);
lean_dec_ref_known(v___x_4172_, 1);
v___x_4174_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1));
v___x_4175_ = 0;
v___x_4176_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__8___redArg(v___x_4174_, v___x_4167_, v_a_4173_, v___f_4171_, v___x_4175_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_);
return v___x_4176_;
}
else
{
lean_object* v_a_4177_; lean_object* v___x_4179_; uint8_t v_isShared_4180_; uint8_t v_isSharedCheck_4184_; 
lean_dec_ref(v___f_4171_);
v_a_4177_ = lean_ctor_get(v___x_4172_, 0);
v_isSharedCheck_4184_ = !lean_is_exclusive(v___x_4172_);
if (v_isSharedCheck_4184_ == 0)
{
v___x_4179_ = v___x_4172_;
v_isShared_4180_ = v_isSharedCheck_4184_;
goto v_resetjp_4178_;
}
else
{
lean_inc(v_a_4177_);
lean_dec(v___x_4172_);
v___x_4179_ = lean_box(0);
v_isShared_4180_ = v_isSharedCheck_4184_;
goto v_resetjp_4178_;
}
v_resetjp_4178_:
{
lean_object* v___x_4182_; 
if (v_isShared_4180_ == 0)
{
v___x_4182_ = v___x_4179_;
goto v_reusejp_4181_;
}
else
{
lean_object* v_reuseFailAlloc_4183_; 
v_reuseFailAlloc_4183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4183_, 0, v_a_4177_);
v___x_4182_ = v_reuseFailAlloc_4183_;
goto v_reusejp_4181_;
}
v_reusejp_4181_:
{
return v___x_4182_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7___boxed(lean_object** _args){
lean_object* v___x_4185_ = _args[0];
lean_object* v___x_4186_ = _args[1];
lean_object* v_is_4187_ = _args[2];
lean_object* v_head_4188_ = _args[3];
lean_object* v_ctors_4189_ = _args[4];
lean_object* v_tail_4190_ = _args[5];
lean_object* v_params_4191_ = _args[6];
lean_object* v_numIndices_4192_ = _args[7];
lean_object* v___x_4193_ = _args[8];
lean_object* v___x_4194_ = _args[9];
lean_object* v___x_4195_ = _args[10];
lean_object* v___x_4196_ = _args[11];
lean_object* v___x_4197_ = _args[12];
lean_object* v_val_4198_ = _args[13];
lean_object* v___x_4199_ = _args[14];
lean_object* v_declName_4200_ = _args[15];
lean_object* v_levelParams_4201_ = _args[16];
lean_object* v___x_4202_ = _args[17];
lean_object* v_numParams_4203_ = _args[18];
lean_object* v___x_4204_ = _args[19];
lean_object* v_heq_4205_ = _args[20];
lean_object* v___y_4206_ = _args[21];
lean_object* v___y_4207_ = _args[22];
lean_object* v___y_4208_ = _args[23];
lean_object* v___y_4209_ = _args[24];
lean_object* v___y_4210_ = _args[25];
_start:
{
lean_object* v_res_4211_; 
v_res_4211_ = l_Lean_mkCasesOnSameCtor___lam__7(v___x_4185_, v___x_4186_, v_is_4187_, v_head_4188_, v_ctors_4189_, v_tail_4190_, v_params_4191_, v_numIndices_4192_, v___x_4193_, v___x_4194_, v___x_4195_, v___x_4196_, v___x_4197_, v_val_4198_, v___x_4199_, v_declName_4200_, v_levelParams_4201_, v___x_4202_, v_numParams_4203_, v___x_4204_, v_heq_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_);
lean_dec(v___y_4209_);
lean_dec_ref(v___y_4208_);
lean_dec(v___y_4207_);
lean_dec_ref(v___y_4206_);
return v_res_4211_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8(lean_object* v___x_4212_, lean_object* v_x1_4213_, lean_object* v_indName_4214_, lean_object* v_tail_4215_, lean_object* v_params_4216_, lean_object* v_is_4217_, lean_object* v___x_4218_, lean_object* v_head_4219_, lean_object* v_ctors_4220_, lean_object* v_numIndices_4221_, lean_object* v___x_4222_, lean_object* v___x_4223_, lean_object* v_val_4224_, lean_object* v_declName_4225_, lean_object* v_levelParams_4226_, lean_object* v_numParams_4227_, lean_object* v___x_4228_, lean_object* v_x2_4229_, lean_object* v_x_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_){
_start:
{
lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___f_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; 
v___x_4236_ = lean_unsigned_to_nat(0u);
v___x_4237_ = lean_array_get_borrowed(v___x_4212_, v_x1_4213_, v___x_4236_);
v___x_4238_ = lean_array_get_borrowed(v___x_4212_, v_x2_4229_, v___x_4236_);
v___x_4239_ = l_Lean_mkCtorIdxName(v_indName_4214_);
lean_inc(v_tail_4215_);
v___x_4240_ = l_Lean_mkConst(v___x_4239_, v_tail_4215_);
lean_inc_ref(v_params_4216_);
v___x_4241_ = l_Array_append___redArg(v_params_4216_, v_is_4217_);
v___x_4242_ = lean_mk_empty_array_with_capacity(v___x_4218_);
lean_inc_n(v___x_4237_, 2);
lean_inc_ref_n(v___x_4242_, 2);
v___x_4243_ = lean_array_push(v___x_4242_, v___x_4237_);
lean_inc_ref(v___x_4241_);
v___x_4244_ = l_Array_append___redArg(v___x_4241_, v___x_4243_);
lean_inc_ref(v___x_4240_);
v___x_4245_ = l_Lean_mkAppN(v___x_4240_, v___x_4244_);
lean_dec_ref(v___x_4244_);
lean_inc_n(v___x_4238_, 2);
v___x_4246_ = lean_array_push(v___x_4242_, v___x_4238_);
lean_inc_ref(v___x_4246_);
v___f_4247_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__7___boxed), 26, 20);
lean_closure_set(v___f_4247_, 0, v___x_4237_);
lean_closure_set(v___f_4247_, 1, v___x_4238_);
lean_closure_set(v___f_4247_, 2, v_is_4217_);
lean_closure_set(v___f_4247_, 3, v_head_4219_);
lean_closure_set(v___f_4247_, 4, v_ctors_4220_);
lean_closure_set(v___f_4247_, 5, v_tail_4215_);
lean_closure_set(v___f_4247_, 6, v_params_4216_);
lean_closure_set(v___f_4247_, 7, v_numIndices_4221_);
lean_closure_set(v___f_4247_, 8, v___x_4218_);
lean_closure_set(v___f_4247_, 9, v___x_4222_);
lean_closure_set(v___f_4247_, 10, v___x_4223_);
lean_closure_set(v___f_4247_, 11, v___x_4243_);
lean_closure_set(v___f_4247_, 12, v___x_4246_);
lean_closure_set(v___f_4247_, 13, v_val_4224_);
lean_closure_set(v___f_4247_, 14, v___x_4242_);
lean_closure_set(v___f_4247_, 15, v_declName_4225_);
lean_closure_set(v___f_4247_, 16, v_levelParams_4226_);
lean_closure_set(v___f_4247_, 17, v___x_4236_);
lean_closure_set(v___f_4247_, 18, v_numParams_4227_);
lean_closure_set(v___f_4247_, 19, v___x_4228_);
v___x_4248_ = l_Array_append___redArg(v___x_4241_, v___x_4246_);
lean_dec_ref(v___x_4246_);
v___x_4249_ = l_Lean_mkAppN(v___x_4240_, v___x_4248_);
lean_dec_ref(v___x_4248_);
v___x_4250_ = l_Lean_Meta_mkEq(v___x_4245_, v___x_4249_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_);
if (lean_obj_tag(v___x_4250_) == 0)
{
lean_object* v_a_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; 
v_a_4251_ = lean_ctor_get(v___x_4250_, 0);
lean_inc(v_a_4251_);
lean_dec_ref_known(v___x_4250_, 1);
v___x_4252_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___closed__1));
v___x_4253_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v___x_4252_, v_a_4251_, v___f_4247_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_);
return v___x_4253_;
}
else
{
lean_object* v_a_4254_; lean_object* v___x_4256_; uint8_t v_isShared_4257_; uint8_t v_isSharedCheck_4261_; 
lean_dec_ref(v___f_4247_);
v_a_4254_ = lean_ctor_get(v___x_4250_, 0);
v_isSharedCheck_4261_ = !lean_is_exclusive(v___x_4250_);
if (v_isSharedCheck_4261_ == 0)
{
v___x_4256_ = v___x_4250_;
v_isShared_4257_ = v_isSharedCheck_4261_;
goto v_resetjp_4255_;
}
else
{
lean_inc(v_a_4254_);
lean_dec(v___x_4250_);
v___x_4256_ = lean_box(0);
v_isShared_4257_ = v_isSharedCheck_4261_;
goto v_resetjp_4255_;
}
v_resetjp_4255_:
{
lean_object* v___x_4259_; 
if (v_isShared_4257_ == 0)
{
v___x_4259_ = v___x_4256_;
goto v_reusejp_4258_;
}
else
{
lean_object* v_reuseFailAlloc_4260_; 
v_reuseFailAlloc_4260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4260_, 0, v_a_4254_);
v___x_4259_ = v_reuseFailAlloc_4260_;
goto v_reusejp_4258_;
}
v_reusejp_4258_:
{
return v___x_4259_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8___boxed(lean_object** _args){
lean_object* v___x_4262_ = _args[0];
lean_object* v_x1_4263_ = _args[1];
lean_object* v_indName_4264_ = _args[2];
lean_object* v_tail_4265_ = _args[3];
lean_object* v_params_4266_ = _args[4];
lean_object* v_is_4267_ = _args[5];
lean_object* v___x_4268_ = _args[6];
lean_object* v_head_4269_ = _args[7];
lean_object* v_ctors_4270_ = _args[8];
lean_object* v_numIndices_4271_ = _args[9];
lean_object* v___x_4272_ = _args[10];
lean_object* v___x_4273_ = _args[11];
lean_object* v_val_4274_ = _args[12];
lean_object* v_declName_4275_ = _args[13];
lean_object* v_levelParams_4276_ = _args[14];
lean_object* v_numParams_4277_ = _args[15];
lean_object* v___x_4278_ = _args[16];
lean_object* v_x2_4279_ = _args[17];
lean_object* v_x_4280_ = _args[18];
lean_object* v___y_4281_ = _args[19];
lean_object* v___y_4282_ = _args[20];
lean_object* v___y_4283_ = _args[21];
lean_object* v___y_4284_ = _args[22];
lean_object* v___y_4285_ = _args[23];
_start:
{
lean_object* v_res_4286_; 
v_res_4286_ = l_Lean_mkCasesOnSameCtor___lam__8(v___x_4262_, v_x1_4263_, v_indName_4264_, v_tail_4265_, v_params_4266_, v_is_4267_, v___x_4268_, v_head_4269_, v_ctors_4270_, v_numIndices_4271_, v___x_4272_, v___x_4273_, v_val_4274_, v_declName_4275_, v_levelParams_4276_, v_numParams_4277_, v___x_4278_, v_x2_4279_, v_x_4280_, v___y_4281_, v___y_4282_, v___y_4283_, v___y_4284_);
lean_dec(v___y_4284_);
lean_dec_ref(v___y_4283_);
lean_dec(v___y_4282_);
lean_dec_ref(v___y_4281_);
lean_dec_ref(v_x_4280_);
lean_dec_ref(v_x2_4279_);
lean_dec_ref(v_x1_4263_);
lean_dec_ref(v___x_4262_);
return v_res_4286_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9(lean_object* v___x_4287_, lean_object* v_indName_4288_, lean_object* v_tail_4289_, lean_object* v_params_4290_, lean_object* v_is_4291_, lean_object* v___x_4292_, lean_object* v_head_4293_, lean_object* v_ctors_4294_, lean_object* v_numIndices_4295_, lean_object* v___x_4296_, lean_object* v___x_4297_, lean_object* v_val_4298_, lean_object* v_declName_4299_, lean_object* v_levelParams_4300_, lean_object* v_numParams_4301_, lean_object* v___x_4302_, lean_object* v_t_4303_, lean_object* v___x_4304_, lean_object* v_x1_4305_, lean_object* v_x_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_){
_start:
{
lean_object* v___f_4312_; uint8_t v___x_4313_; lean_object* v___x_4314_; 
v___f_4312_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__8___boxed), 24, 17);
lean_closure_set(v___f_4312_, 0, v___x_4287_);
lean_closure_set(v___f_4312_, 1, v_x1_4305_);
lean_closure_set(v___f_4312_, 2, v_indName_4288_);
lean_closure_set(v___f_4312_, 3, v_tail_4289_);
lean_closure_set(v___f_4312_, 4, v_params_4290_);
lean_closure_set(v___f_4312_, 5, v_is_4291_);
lean_closure_set(v___f_4312_, 6, v___x_4292_);
lean_closure_set(v___f_4312_, 7, v_head_4293_);
lean_closure_set(v___f_4312_, 8, v_ctors_4294_);
lean_closure_set(v___f_4312_, 9, v_numIndices_4295_);
lean_closure_set(v___f_4312_, 10, v___x_4296_);
lean_closure_set(v___f_4312_, 11, v___x_4297_);
lean_closure_set(v___f_4312_, 12, v_val_4298_);
lean_closure_set(v___f_4312_, 13, v_declName_4299_);
lean_closure_set(v___f_4312_, 14, v_levelParams_4300_);
lean_closure_set(v___f_4312_, 15, v_numParams_4301_);
lean_closure_set(v___f_4312_, 16, v___x_4302_);
v___x_4313_ = 0;
v___x_4314_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_4303_, v___x_4304_, v___f_4312_, v___x_4313_, v___x_4313_, v___y_4307_, v___y_4308_, v___y_4309_, v___y_4310_);
return v___x_4314_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9___boxed(lean_object** _args){
lean_object* v___x_4315_ = _args[0];
lean_object* v_indName_4316_ = _args[1];
lean_object* v_tail_4317_ = _args[2];
lean_object* v_params_4318_ = _args[3];
lean_object* v_is_4319_ = _args[4];
lean_object* v___x_4320_ = _args[5];
lean_object* v_head_4321_ = _args[6];
lean_object* v_ctors_4322_ = _args[7];
lean_object* v_numIndices_4323_ = _args[8];
lean_object* v___x_4324_ = _args[9];
lean_object* v___x_4325_ = _args[10];
lean_object* v_val_4326_ = _args[11];
lean_object* v_declName_4327_ = _args[12];
lean_object* v_levelParams_4328_ = _args[13];
lean_object* v_numParams_4329_ = _args[14];
lean_object* v___x_4330_ = _args[15];
lean_object* v_t_4331_ = _args[16];
lean_object* v___x_4332_ = _args[17];
lean_object* v_x1_4333_ = _args[18];
lean_object* v_x_4334_ = _args[19];
lean_object* v___y_4335_ = _args[20];
lean_object* v___y_4336_ = _args[21];
lean_object* v___y_4337_ = _args[22];
lean_object* v___y_4338_ = _args[23];
lean_object* v___y_4339_ = _args[24];
_start:
{
lean_object* v_res_4340_; 
v_res_4340_ = l_Lean_mkCasesOnSameCtor___lam__9(v___x_4315_, v_indName_4316_, v_tail_4317_, v_params_4318_, v_is_4319_, v___x_4320_, v_head_4321_, v_ctors_4322_, v_numIndices_4323_, v___x_4324_, v___x_4325_, v_val_4326_, v_declName_4327_, v_levelParams_4328_, v_numParams_4329_, v___x_4330_, v_t_4331_, v___x_4332_, v_x1_4333_, v_x_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_);
lean_dec(v___y_4338_);
lean_dec_ref(v___y_4337_);
lean_dec(v___y_4336_);
lean_dec_ref(v___y_4335_);
lean_dec_ref(v_x_4334_);
return v_res_4340_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10(lean_object* v___x_4341_, lean_object* v_indName_4342_, lean_object* v_tail_4343_, lean_object* v_params_4344_, lean_object* v_head_4345_, lean_object* v_ctors_4346_, lean_object* v_numIndices_4347_, lean_object* v___x_4348_, lean_object* v___x_4349_, lean_object* v_val_4350_, lean_object* v_declName_4351_, lean_object* v_levelParams_4352_, lean_object* v_numParams_4353_, lean_object* v___x_4354_, lean_object* v_is_4355_, lean_object* v_t_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_){
_start:
{
lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___f_4364_; uint8_t v___x_4365_; lean_object* v___x_4366_; 
v___x_4362_ = lean_unsigned_to_nat(1u);
v___x_4363_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0));
lean_inc_ref(v_t_4356_);
v___f_4364_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__9___boxed), 25, 18);
lean_closure_set(v___f_4364_, 0, v___x_4341_);
lean_closure_set(v___f_4364_, 1, v_indName_4342_);
lean_closure_set(v___f_4364_, 2, v_tail_4343_);
lean_closure_set(v___f_4364_, 3, v_params_4344_);
lean_closure_set(v___f_4364_, 4, v_is_4355_);
lean_closure_set(v___f_4364_, 5, v___x_4362_);
lean_closure_set(v___f_4364_, 6, v_head_4345_);
lean_closure_set(v___f_4364_, 7, v_ctors_4346_);
lean_closure_set(v___f_4364_, 8, v_numIndices_4347_);
lean_closure_set(v___f_4364_, 9, v___x_4348_);
lean_closure_set(v___f_4364_, 10, v___x_4349_);
lean_closure_set(v___f_4364_, 11, v_val_4350_);
lean_closure_set(v___f_4364_, 12, v_declName_4351_);
lean_closure_set(v___f_4364_, 13, v_levelParams_4352_);
lean_closure_set(v___f_4364_, 14, v_numParams_4353_);
lean_closure_set(v___f_4364_, 15, v___x_4354_);
lean_closure_set(v___f_4364_, 16, v_t_4356_);
lean_closure_set(v___f_4364_, 17, v___x_4363_);
v___x_4365_ = 0;
v___x_4366_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_t_4356_, v___x_4363_, v___f_4364_, v___x_4365_, v___x_4365_, v___y_4357_, v___y_4358_, v___y_4359_, v___y_4360_);
return v___x_4366_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10___boxed(lean_object** _args){
lean_object* v___x_4367_ = _args[0];
lean_object* v_indName_4368_ = _args[1];
lean_object* v_tail_4369_ = _args[2];
lean_object* v_params_4370_ = _args[3];
lean_object* v_head_4371_ = _args[4];
lean_object* v_ctors_4372_ = _args[5];
lean_object* v_numIndices_4373_ = _args[6];
lean_object* v___x_4374_ = _args[7];
lean_object* v___x_4375_ = _args[8];
lean_object* v_val_4376_ = _args[9];
lean_object* v_declName_4377_ = _args[10];
lean_object* v_levelParams_4378_ = _args[11];
lean_object* v_numParams_4379_ = _args[12];
lean_object* v___x_4380_ = _args[13];
lean_object* v_is_4381_ = _args[14];
lean_object* v_t_4382_ = _args[15];
lean_object* v___y_4383_ = _args[16];
lean_object* v___y_4384_ = _args[17];
lean_object* v___y_4385_ = _args[18];
lean_object* v___y_4386_ = _args[19];
lean_object* v___y_4387_ = _args[20];
_start:
{
lean_object* v_res_4388_; 
v_res_4388_ = l_Lean_mkCasesOnSameCtor___lam__10(v___x_4367_, v_indName_4368_, v_tail_4369_, v_params_4370_, v_head_4371_, v_ctors_4372_, v_numIndices_4373_, v___x_4374_, v___x_4375_, v_val_4376_, v_declName_4377_, v_levelParams_4378_, v_numParams_4379_, v___x_4380_, v_is_4381_, v_t_4382_, v___y_4383_, v___y_4384_, v___y_4385_, v___y_4386_);
lean_dec(v___y_4386_);
lean_dec_ref(v___y_4385_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
return v_res_4388_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11(lean_object* v___x_4389_, lean_object* v_indName_4390_, lean_object* v_tail_4391_, lean_object* v_head_4392_, lean_object* v_ctors_4393_, lean_object* v_numIndices_4394_, lean_object* v___x_4395_, lean_object* v___x_4396_, lean_object* v_val_4397_, lean_object* v_declName_4398_, lean_object* v_levelParams_4399_, lean_object* v_numParams_4400_, lean_object* v_params_4401_, lean_object* v_t_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_){
_start:
{
lean_object* v___x_4408_; lean_object* v___f_4409_; lean_object* v___x_4410_; uint8_t v___x_4411_; lean_object* v___x_4412_; 
v___x_4408_ = l_Lean_Expr_bindingBody_x21(v_t_4402_);
lean_inc_ref(v___x_4408_);
lean_inc(v_numIndices_4394_);
v___f_4409_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__10___boxed), 21, 14);
lean_closure_set(v___f_4409_, 0, v___x_4389_);
lean_closure_set(v___f_4409_, 1, v_indName_4390_);
lean_closure_set(v___f_4409_, 2, v_tail_4391_);
lean_closure_set(v___f_4409_, 3, v_params_4401_);
lean_closure_set(v___f_4409_, 4, v_head_4392_);
lean_closure_set(v___f_4409_, 5, v_ctors_4393_);
lean_closure_set(v___f_4409_, 6, v_numIndices_4394_);
lean_closure_set(v___f_4409_, 7, v___x_4395_);
lean_closure_set(v___f_4409_, 8, v___x_4396_);
lean_closure_set(v___f_4409_, 9, v_val_4397_);
lean_closure_set(v___f_4409_, 10, v_declName_4398_);
lean_closure_set(v___f_4409_, 11, v_levelParams_4399_);
lean_closure_set(v___f_4409_, 12, v_numParams_4400_);
lean_closure_set(v___f_4409_, 13, v___x_4408_);
v___x_4410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4410_, 0, v_numIndices_4394_);
v___x_4411_ = 0;
v___x_4412_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_4408_, v___x_4410_, v___f_4409_, v___x_4411_, v___x_4411_, v___y_4403_, v___y_4404_, v___y_4405_, v___y_4406_);
return v___x_4412_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11___boxed(lean_object** _args){
lean_object* v___x_4413_ = _args[0];
lean_object* v_indName_4414_ = _args[1];
lean_object* v_tail_4415_ = _args[2];
lean_object* v_head_4416_ = _args[3];
lean_object* v_ctors_4417_ = _args[4];
lean_object* v_numIndices_4418_ = _args[5];
lean_object* v___x_4419_ = _args[6];
lean_object* v___x_4420_ = _args[7];
lean_object* v_val_4421_ = _args[8];
lean_object* v_declName_4422_ = _args[9];
lean_object* v_levelParams_4423_ = _args[10];
lean_object* v_numParams_4424_ = _args[11];
lean_object* v_params_4425_ = _args[12];
lean_object* v_t_4426_ = _args[13];
lean_object* v___y_4427_ = _args[14];
lean_object* v___y_4428_ = _args[15];
lean_object* v___y_4429_ = _args[16];
lean_object* v___y_4430_ = _args[17];
lean_object* v___y_4431_ = _args[18];
_start:
{
lean_object* v_res_4432_; 
v_res_4432_ = l_Lean_mkCasesOnSameCtor___lam__11(v___x_4413_, v_indName_4414_, v_tail_4415_, v_head_4416_, v_ctors_4417_, v_numIndices_4418_, v___x_4419_, v___x_4420_, v_val_4421_, v_declName_4422_, v_levelParams_4423_, v_numParams_4424_, v_params_4425_, v_t_4426_, v___y_4427_, v___y_4428_, v___y_4429_, v___y_4430_);
lean_dec(v___y_4430_);
lean_dec_ref(v___y_4429_);
lean_dec(v___y_4428_);
lean_dec_ref(v___y_4427_);
lean_dec_ref(v_t_4426_);
return v_res_4432_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___closed__3(void){
_start:
{
lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; lean_object* v___x_4442_; 
v___x_4437_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__2));
v___x_4438_ = lean_unsigned_to_nat(58u);
v___x_4439_ = lean_unsigned_to_nat(142u);
v___x_4440_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__2));
v___x_4441_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_4442_ = l_mkPanicMessageWithDecl(v___x_4441_, v___x_4440_, v___x_4439_, v___x_4438_, v___x_4437_);
return v___x_4442_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___closed__4(void){
_start:
{
lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; 
v___x_4443_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__4));
v___x_4444_ = lean_unsigned_to_nat(60u);
v___x_4445_ = lean_unsigned_to_nat(136u);
v___x_4446_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__2));
v___x_4447_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_4448_ = l_mkPanicMessageWithDecl(v___x_4447_, v___x_4446_, v___x_4445_, v___x_4444_, v___x_4443_);
return v___x_4448_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor(lean_object* v_declName_4449_, lean_object* v_indName_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_, lean_object* v_a_4453_, lean_object* v_a_4454_){
_start:
{
lean_object* v___x_4456_; lean_object* v___x_4457_; 
v___x_4456_ = l_Lean_instInhabitedExpr;
lean_inc(v_indName_4450_);
v___x_4457_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_indName_4450_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_);
if (lean_obj_tag(v___x_4457_) == 0)
{
lean_object* v_a_4458_; 
v_a_4458_ = lean_ctor_get(v___x_4457_, 0);
lean_inc(v_a_4458_);
lean_dec_ref_known(v___x_4457_, 1);
if (lean_obj_tag(v_a_4458_) == 5)
{
lean_object* v_val_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; 
v_val_4459_ = lean_ctor_get(v_a_4458_, 0);
lean_inc_ref(v_val_4459_);
lean_dec_ref_known(v_a_4458_, 1);
v___x_4460_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__1));
lean_inc(v_declName_4449_);
v___x_4461_ = l_Lean_Name_append(v_declName_4449_, v___x_4460_);
lean_inc(v_indName_4450_);
lean_inc(v___x_4461_);
v___x_4462_ = l_Lean_mkCasesOnSameCtorHet(v___x_4461_, v_indName_4450_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_);
if (lean_obj_tag(v___x_4462_) == 0)
{
lean_object* v___x_4464_; uint8_t v_isShared_4465_; uint8_t v_isSharedCheck_4494_; 
v_isSharedCheck_4494_ = !lean_is_exclusive(v___x_4462_);
if (v_isSharedCheck_4494_ == 0)
{
lean_object* v_unused_4495_; 
v_unused_4495_ = lean_ctor_get(v___x_4462_, 0);
lean_dec(v_unused_4495_);
v___x_4464_ = v___x_4462_;
v_isShared_4465_ = v_isSharedCheck_4494_;
goto v_resetjp_4463_;
}
else
{
lean_dec(v___x_4462_);
v___x_4464_ = lean_box(0);
v_isShared_4465_ = v_isSharedCheck_4494_;
goto v_resetjp_4463_;
}
v_resetjp_4463_:
{
lean_object* v___x_4466_; lean_object* v___x_4467_; 
lean_inc(v_indName_4450_);
v___x_4466_ = l_Lean_mkCasesOnName(v_indName_4450_);
v___x_4467_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v___x_4466_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_);
if (lean_obj_tag(v___x_4467_) == 0)
{
lean_object* v_a_4468_; lean_object* v_levelParams_4469_; lean_object* v_type_4470_; lean_object* v___x_4471_; lean_object* v___x_4472_; 
v_a_4468_ = lean_ctor_get(v___x_4467_, 0);
lean_inc(v_a_4468_);
lean_dec_ref_known(v___x_4467_, 1);
v_levelParams_4469_ = lean_ctor_get(v_a_4468_, 1);
lean_inc_n(v_levelParams_4469_, 2);
v_type_4470_ = lean_ctor_get(v_a_4468_, 2);
lean_inc_ref(v_type_4470_);
lean_dec(v_a_4468_);
v___x_4471_ = lean_box(0);
v___x_4472_ = l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(v_levelParams_4469_, v___x_4471_);
if (lean_obj_tag(v___x_4472_) == 1)
{
lean_object* v_head_4473_; lean_object* v_tail_4474_; lean_object* v_numParams_4475_; lean_object* v_numIndices_4476_; lean_object* v_ctors_4477_; lean_object* v___f_4478_; lean_object* v___x_4480_; 
v_head_4473_ = lean_ctor_get(v___x_4472_, 0);
lean_inc(v_head_4473_);
v_tail_4474_ = lean_ctor_get(v___x_4472_, 1);
lean_inc(v_tail_4474_);
v_numParams_4475_ = lean_ctor_get(v_val_4459_, 1);
lean_inc_n(v_numParams_4475_, 2);
v_numIndices_4476_ = lean_ctor_get(v_val_4459_, 2);
lean_inc(v_numIndices_4476_);
v_ctors_4477_ = lean_ctor_get(v_val_4459_, 4);
lean_inc(v_ctors_4477_);
v___f_4478_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__11___boxed), 19, 12);
lean_closure_set(v___f_4478_, 0, v___x_4456_);
lean_closure_set(v___f_4478_, 1, v_indName_4450_);
lean_closure_set(v___f_4478_, 2, v_tail_4474_);
lean_closure_set(v___f_4478_, 3, v_head_4473_);
lean_closure_set(v___f_4478_, 4, v_ctors_4477_);
lean_closure_set(v___f_4478_, 5, v_numIndices_4476_);
lean_closure_set(v___f_4478_, 6, v___x_4461_);
lean_closure_set(v___f_4478_, 7, v___x_4472_);
lean_closure_set(v___f_4478_, 8, v_val_4459_);
lean_closure_set(v___f_4478_, 9, v_declName_4449_);
lean_closure_set(v___f_4478_, 10, v_levelParams_4469_);
lean_closure_set(v___f_4478_, 11, v_numParams_4475_);
if (v_isShared_4465_ == 0)
{
lean_ctor_set_tag(v___x_4464_, 1);
lean_ctor_set(v___x_4464_, 0, v_numParams_4475_);
v___x_4480_ = v___x_4464_;
goto v_reusejp_4479_;
}
else
{
lean_object* v_reuseFailAlloc_4483_; 
v_reuseFailAlloc_4483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4483_, 0, v_numParams_4475_);
v___x_4480_ = v_reuseFailAlloc_4483_;
goto v_reusejp_4479_;
}
v_reusejp_4479_:
{
uint8_t v___x_4481_; lean_object* v___x_4482_; 
v___x_4481_ = 0;
v___x_4482_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_type_4470_, v___x_4480_, v___f_4478_, v___x_4481_, v___x_4481_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_);
return v___x_4482_;
}
}
else
{
lean_object* v___x_4484_; lean_object* v___x_4485_; 
lean_dec(v___x_4472_);
lean_dec_ref(v_type_4470_);
lean_dec(v_levelParams_4469_);
lean_del_object(v___x_4464_);
lean_dec(v___x_4461_);
lean_dec_ref(v_val_4459_);
lean_dec(v_indName_4450_);
lean_dec(v_declName_4449_);
v___x_4484_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___closed__3, &l_Lean_mkCasesOnSameCtor___closed__3_once, _init_l_Lean_mkCasesOnSameCtor___closed__3);
v___x_4485_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_4484_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_);
return v___x_4485_;
}
}
else
{
lean_object* v_a_4486_; lean_object* v___x_4488_; uint8_t v_isShared_4489_; uint8_t v_isSharedCheck_4493_; 
lean_del_object(v___x_4464_);
lean_dec(v___x_4461_);
lean_dec_ref(v_val_4459_);
lean_dec(v_indName_4450_);
lean_dec(v_declName_4449_);
v_a_4486_ = lean_ctor_get(v___x_4467_, 0);
v_isSharedCheck_4493_ = !lean_is_exclusive(v___x_4467_);
if (v_isSharedCheck_4493_ == 0)
{
v___x_4488_ = v___x_4467_;
v_isShared_4489_ = v_isSharedCheck_4493_;
goto v_resetjp_4487_;
}
else
{
lean_inc(v_a_4486_);
lean_dec(v___x_4467_);
v___x_4488_ = lean_box(0);
v_isShared_4489_ = v_isSharedCheck_4493_;
goto v_resetjp_4487_;
}
v_resetjp_4487_:
{
lean_object* v___x_4491_; 
if (v_isShared_4489_ == 0)
{
v___x_4491_ = v___x_4488_;
goto v_reusejp_4490_;
}
else
{
lean_object* v_reuseFailAlloc_4492_; 
v_reuseFailAlloc_4492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4492_, 0, v_a_4486_);
v___x_4491_ = v_reuseFailAlloc_4492_;
goto v_reusejp_4490_;
}
v_reusejp_4490_:
{
return v___x_4491_;
}
}
}
}
}
else
{
lean_dec(v___x_4461_);
lean_dec_ref(v_val_4459_);
lean_dec(v_indName_4450_);
lean_dec(v_declName_4449_);
return v___x_4462_;
}
}
else
{
lean_object* v___x_4496_; lean_object* v___x_4497_; 
lean_dec(v_a_4458_);
lean_dec(v_indName_4450_);
lean_dec(v_declName_4449_);
v___x_4496_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___closed__4, &l_Lean_mkCasesOnSameCtor___closed__4_once, _init_l_Lean_mkCasesOnSameCtor___closed__4);
v___x_4497_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__16(v___x_4496_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_);
return v___x_4497_;
}
}
else
{
lean_object* v_a_4498_; lean_object* v___x_4500_; uint8_t v_isShared_4501_; uint8_t v_isSharedCheck_4505_; 
lean_dec(v_indName_4450_);
lean_dec(v_declName_4449_);
v_a_4498_ = lean_ctor_get(v___x_4457_, 0);
v_isSharedCheck_4505_ = !lean_is_exclusive(v___x_4457_);
if (v_isSharedCheck_4505_ == 0)
{
v___x_4500_ = v___x_4457_;
v_isShared_4501_ = v_isSharedCheck_4505_;
goto v_resetjp_4499_;
}
else
{
lean_inc(v_a_4498_);
lean_dec(v___x_4457_);
v___x_4500_ = lean_box(0);
v_isShared_4501_ = v_isSharedCheck_4505_;
goto v_resetjp_4499_;
}
v_resetjp_4499_:
{
lean_object* v___x_4503_; 
if (v_isShared_4501_ == 0)
{
v___x_4503_ = v___x_4500_;
goto v_reusejp_4502_;
}
else
{
lean_object* v_reuseFailAlloc_4504_; 
v_reuseFailAlloc_4504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4504_, 0, v_a_4498_);
v___x_4503_ = v_reuseFailAlloc_4504_;
goto v_reusejp_4502_;
}
v_reusejp_4502_:
{
return v___x_4503_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___boxed(lean_object* v_declName_4506_, lean_object* v_indName_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_){
_start:
{
lean_object* v_res_4513_; 
v_res_4513_ = l_Lean_mkCasesOnSameCtor(v_declName_4506_, v_indName_4507_, v_a_4508_, v_a_4509_, v_a_4510_, v_a_4511_);
lean_dec(v_a_4511_);
lean_dec_ref(v_a_4510_);
lean_dec(v_a_4509_);
lean_dec_ref(v_a_4508_);
return v_res_4513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(lean_object* v_tail_4514_, lean_object* v_params_4515_, lean_object* v_motive_4516_, lean_object* v_as_4517_, size_t v_sz_4518_, size_t v_i_4519_, lean_object* v_bs_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_, lean_object* v___y_4524_){
_start:
{
lean_object* v___x_4526_; 
v___x_4526_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4514_, v_params_4515_, v_motive_4516_, v_sz_4518_, v_i_4519_, v_bs_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_);
return v___x_4526_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___boxed(lean_object* v_tail_4527_, lean_object* v_params_4528_, lean_object* v_motive_4529_, lean_object* v_as_4530_, lean_object* v_sz_4531_, lean_object* v_i_4532_, lean_object* v_bs_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_){
_start:
{
size_t v_sz_boxed_4539_; size_t v_i_boxed_4540_; lean_object* v_res_4541_; 
v_sz_boxed_4539_ = lean_unbox_usize(v_sz_4531_);
lean_dec(v_sz_4531_);
v_i_boxed_4540_ = lean_unbox_usize(v_i_4532_);
lean_dec(v_i_4532_);
v_res_4541_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(v_tail_4527_, v_params_4528_, v_motive_4529_, v_as_4530_, v_sz_boxed_4539_, v_i_boxed_4540_, v_bs_4533_, v___y_4534_, v___y_4535_, v___y_4536_, v___y_4537_);
lean_dec(v___y_4537_);
lean_dec_ref(v___y_4536_);
lean_dec(v___y_4535_);
lean_dec_ref(v___y_4534_);
lean_dec_ref(v_as_4530_);
lean_dec_ref(v_params_4528_);
return v_res_4541_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(lean_object* v_tail_4542_, lean_object* v_params_4543_, lean_object* v_a_4544_, lean_object* v_snd_4545_, lean_object* v_alts_4546_, lean_object* v_as_4547_, size_t v_sz_4548_, size_t v_i_4549_, lean_object* v_bs_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_){
_start:
{
lean_object* v___x_4556_; 
v___x_4556_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_4542_, v_params_4543_, v_a_4544_, v_snd_4545_, v_alts_4546_, v_sz_4548_, v_i_4549_, v_bs_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_);
return v___x_4556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___boxed(lean_object* v_tail_4557_, lean_object* v_params_4558_, lean_object* v_a_4559_, lean_object* v_snd_4560_, lean_object* v_alts_4561_, lean_object* v_as_4562_, lean_object* v_sz_4563_, lean_object* v_i_4564_, lean_object* v_bs_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_){
_start:
{
size_t v_sz_boxed_4571_; size_t v_i_boxed_4572_; lean_object* v_res_4573_; 
v_sz_boxed_4571_ = lean_unbox_usize(v_sz_4563_);
lean_dec(v_sz_4563_);
v_i_boxed_4572_ = lean_unbox_usize(v_i_4564_);
lean_dec(v_i_4564_);
v_res_4573_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(v_tail_4557_, v_params_4558_, v_a_4559_, v_snd_4560_, v_alts_4561_, v_as_4562_, v_sz_boxed_4571_, v_i_boxed_4572_, v_bs_4565_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_);
lean_dec(v___y_4569_);
lean_dec_ref(v___y_4568_);
lean_dec(v___y_4567_);
lean_dec_ref(v___y_4566_);
lean_dec_ref(v_as_4562_);
lean_dec_ref(v_params_4558_);
return v_res_4573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(lean_object* v_matcherName_4574_, lean_object* v_info_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_){
_start:
{
lean_object* v___x_4581_; 
v___x_4581_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_matcherName_4574_, v_info_4575_, v___y_4577_, v___y_4579_);
return v___x_4581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___boxed(lean_object* v_matcherName_4582_, lean_object* v_info_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_){
_start:
{
lean_object* v_res_4589_; 
v_res_4589_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(v_matcherName_4582_, v_info_4583_, v___y_4584_, v___y_4585_, v___y_4586_, v___y_4587_);
lean_dec(v___y_4587_);
lean_dec_ref(v___y_4586_);
lean_dec(v___y_4585_);
lean_dec_ref(v___y_4584_);
return v_res_4589_;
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
