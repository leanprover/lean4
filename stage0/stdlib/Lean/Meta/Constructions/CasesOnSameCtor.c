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
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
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
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_mkConstructorElimName(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withNewEqs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Pi_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_mkCtorIdxName(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withSharedCtorIndices___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferArgumentTypesN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_Cases_unifyEqs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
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
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
static const lean_closure_object l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3___closed__0 = (const lean_object*)&l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__5;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___boxed(lean_object**);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "alt"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__15(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__15___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__2 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__3 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__4 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__5 = (const lean_object*)&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16___closed__0 = (const lean_object*)&l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__27;
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__3;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__4;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "unifyEqns\? unexpectedly closed goal"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "could not apply "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " to close\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(87, 186, 243, 194, 96, 12, 218, 7)}};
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
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3(lean_object* v_msg_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_){
_start:
{
lean_object* v___f_8_; lean_object* v___x_11437__overap_9_; lean_object* v___x_10_; 
v___f_8_ = ((lean_object*)(l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3___closed__0));
v___x_11437__overap_9_ = lean_panic_fn_borrowed(v___f_8_, v_msg_2_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
v___x_10_ = lean_apply_5(v___x_11437__overap_9_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, lean_box(0));
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3___boxed(lean_object* v_msg_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3(v_msg_11_, v___y_12_, v___y_13_, v___y_14_, v___y_15_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
lean_dec(v___y_13_);
lean_dec_ref(v___y_12_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___lam__0(lean_object* v_k_18_, lean_object* v_b_19_, lean_object* v_c_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v___x_26_; 
lean_inc(v___y_24_);
lean_inc_ref(v___y_23_);
lean_inc(v___y_22_);
lean_inc_ref(v___y_21_);
v___x_26_ = lean_apply_7(v_k_18_, v_b_19_, v_c_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, lean_box(0));
return v___x_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___lam__0___boxed(lean_object* v_k_27_, lean_object* v_b_28_, lean_object* v_c_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___lam__0(v_k_27_, v_b_28_, v_c_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
lean_dec(v___y_33_);
lean_dec_ref(v___y_32_);
lean_dec(v___y_31_);
lean_dec_ref(v___y_30_);
return v_res_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(lean_object* v_type_36_, lean_object* v_k_37_, uint8_t v_cleanupAnnotations_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v___f_44_; uint8_t v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___f_44_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_44_, 0, v_k_37_);
v___x_45_ = 0;
v___x_46_ = lean_box(0);
v___x_47_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_45_, v___x_46_, v_type_36_, v___f_44_, v_cleanupAnnotations_38_, v___x_45_, v___y_39_, v___y_40_, v___y_41_, v___y_42_);
if (lean_obj_tag(v___x_47_) == 0)
{
lean_object* v_a_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_55_; 
v_a_48_ = lean_ctor_get(v___x_47_, 0);
v_isSharedCheck_55_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_55_ == 0)
{
v___x_50_ = v___x_47_;
v_isShared_51_ = v_isSharedCheck_55_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_a_48_);
lean_dec(v___x_47_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_55_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v___x_53_; 
if (v_isShared_51_ == 0)
{
v___x_53_ = v___x_50_;
goto v_reusejp_52_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v_a_48_);
v___x_53_ = v_reuseFailAlloc_54_;
goto v_reusejp_52_;
}
v_reusejp_52_:
{
return v___x_53_;
}
}
}
else
{
lean_object* v_a_56_; lean_object* v___x_58_; uint8_t v_isShared_59_; uint8_t v_isSharedCheck_63_; 
v_a_56_ = lean_ctor_get(v___x_47_, 0);
v_isSharedCheck_63_ = !lean_is_exclusive(v___x_47_);
if (v_isSharedCheck_63_ == 0)
{
v___x_58_ = v___x_47_;
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
else
{
lean_inc(v_a_56_);
lean_dec(v___x_47_);
v___x_58_ = lean_box(0);
v_isShared_59_ = v_isSharedCheck_63_;
goto v_resetjp_57_;
}
v_resetjp_57_:
{
lean_object* v___x_61_; 
if (v_isShared_59_ == 0)
{
v___x_61_ = v___x_58_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v_a_56_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
return v___x_61_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___boxed(lean_object* v_type_64_, lean_object* v_k_65_, lean_object* v_cleanupAnnotations_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_72_; lean_object* v_res_73_; 
v_cleanupAnnotations_boxed_72_ = lean_unbox(v_cleanupAnnotations_66_);
v_res_73_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_type_64_, v_k_65_, v_cleanupAnnotations_boxed_72_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4(lean_object* v_00_u03b1_74_, lean_object* v_type_75_, lean_object* v_k_76_, uint8_t v_cleanupAnnotations_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_type_75_, v_k_76_, v_cleanupAnnotations_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___boxed(lean_object* v_00_u03b1_84_, lean_object* v_type_85_, lean_object* v_k_86_, lean_object* v_cleanupAnnotations_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_93_; lean_object* v_res_94_; 
v_cleanupAnnotations_boxed_93_ = lean_unbox(v_cleanupAnnotations_87_);
v_res_94_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4(v_00_u03b1_84_, v_type_85_, v_k_86_, v_cleanupAnnotations_boxed_93_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___lam__0(lean_object* v_k_95_, lean_object* v_b_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_){
_start:
{
lean_object* v___x_102_; 
lean_inc(v___y_100_);
lean_inc_ref(v___y_99_);
lean_inc(v___y_98_);
lean_inc_ref(v___y_97_);
v___x_102_ = lean_apply_6(v_k_95_, v_b_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, lean_box(0));
return v___x_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___lam__0___boxed(lean_object* v_k_103_, lean_object* v_b_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___lam__0(v_k_103_, v_b_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(lean_object* v_name_111_, uint8_t v_bi_112_, lean_object* v_type_113_, lean_object* v_k_114_, uint8_t v_kind_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_){
_start:
{
lean_object* v___f_121_; lean_object* v___x_122_; 
v___f_121_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_121_, 0, v_k_114_);
v___x_122_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_111_, v_bi_112_, v_type_113_, v___f_121_, v_kind_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_);
if (lean_obj_tag(v___x_122_) == 0)
{
lean_object* v_a_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_130_; 
v_a_123_ = lean_ctor_get(v___x_122_, 0);
v_isSharedCheck_130_ = !lean_is_exclusive(v___x_122_);
if (v_isSharedCheck_130_ == 0)
{
v___x_125_ = v___x_122_;
v_isShared_126_ = v_isSharedCheck_130_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_a_123_);
lean_dec(v___x_122_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_130_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_128_; 
if (v_isShared_126_ == 0)
{
v___x_128_ = v___x_125_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_a_123_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
}
else
{
lean_object* v_a_131_; lean_object* v___x_133_; uint8_t v_isShared_134_; uint8_t v_isSharedCheck_138_; 
v_a_131_ = lean_ctor_get(v___x_122_, 0);
v_isSharedCheck_138_ = !lean_is_exclusive(v___x_122_);
if (v_isSharedCheck_138_ == 0)
{
v___x_133_ = v___x_122_;
v_isShared_134_ = v_isSharedCheck_138_;
goto v_resetjp_132_;
}
else
{
lean_inc(v_a_131_);
lean_dec(v___x_122_);
v___x_133_ = lean_box(0);
v_isShared_134_ = v_isSharedCheck_138_;
goto v_resetjp_132_;
}
v_resetjp_132_:
{
lean_object* v___x_136_; 
if (v_isShared_134_ == 0)
{
v___x_136_ = v___x_133_;
goto v_reusejp_135_;
}
else
{
lean_object* v_reuseFailAlloc_137_; 
v_reuseFailAlloc_137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_137_, 0, v_a_131_);
v___x_136_ = v_reuseFailAlloc_137_;
goto v_reusejp_135_;
}
v_reusejp_135_:
{
return v___x_136_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg___boxed(lean_object* v_name_139_, lean_object* v_bi_140_, lean_object* v_type_141_, lean_object* v_k_142_, lean_object* v_kind_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
uint8_t v_bi_boxed_149_; uint8_t v_kind_boxed_150_; lean_object* v_res_151_; 
v_bi_boxed_149_ = lean_unbox(v_bi_140_);
v_kind_boxed_150_ = lean_unbox(v_kind_143_);
v_res_151_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_name_139_, v_bi_boxed_149_, v_type_141_, v_k_142_, v_kind_boxed_150_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9(lean_object* v_00_u03b1_152_, lean_object* v_name_153_, uint8_t v_bi_154_, lean_object* v_type_155_, lean_object* v_k_156_, uint8_t v_kind_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_name_153_, v_bi_154_, v_type_155_, v_k_156_, v_kind_157_, v___y_158_, v___y_159_, v___y_160_, v___y_161_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___boxed(lean_object* v_00_u03b1_164_, lean_object* v_name_165_, lean_object* v_bi_166_, lean_object* v_type_167_, lean_object* v_k_168_, lean_object* v_kind_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
uint8_t v_bi_boxed_175_; uint8_t v_kind_boxed_176_; lean_object* v_res_177_; 
v_bi_boxed_175_ = lean_unbox(v_bi_166_);
v_kind_boxed_176_ = lean_unbox(v_kind_169_);
v_res_177_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9(v_00_u03b1_164_, v_name_165_, v_bi_boxed_175_, v_type_167_, v_k_168_, v_kind_boxed_176_, v___y_170_, v___y_171_, v___y_172_, v___y_173_);
lean_dec(v___y_173_);
lean_dec_ref(v___y_172_);
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(lean_object* v_type_178_, lean_object* v_maxFVars_x3f_179_, lean_object* v_k_180_, uint8_t v_cleanupAnnotations_181_, uint8_t v_whnfType_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v___f_188_; lean_object* v___x_189_; 
v___f_188_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_188_, 0, v_k_180_);
v___x_189_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_178_, v_maxFVars_x3f_179_, v___f_188_, v_cleanupAnnotations_181_, v_whnfType_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
if (lean_obj_tag(v___x_189_) == 0)
{
lean_object* v_a_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_197_; 
v_a_190_ = lean_ctor_get(v___x_189_, 0);
v_isSharedCheck_197_ = !lean_is_exclusive(v___x_189_);
if (v_isSharedCheck_197_ == 0)
{
v___x_192_ = v___x_189_;
v_isShared_193_ = v_isSharedCheck_197_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_a_190_);
lean_dec(v___x_189_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_197_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_195_; 
if (v_isShared_193_ == 0)
{
v___x_195_ = v___x_192_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_a_190_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
return v___x_195_;
}
}
}
else
{
lean_object* v_a_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_205_; 
v_a_198_ = lean_ctor_get(v___x_189_, 0);
v_isSharedCheck_205_ = !lean_is_exclusive(v___x_189_);
if (v_isSharedCheck_205_ == 0)
{
v___x_200_ = v___x_189_;
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_a_198_);
lean_dec(v___x_189_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_203_; 
if (v_isShared_201_ == 0)
{
v___x_203_ = v___x_200_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_a_198_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg___boxed(lean_object* v_type_206_, lean_object* v_maxFVars_x3f_207_, lean_object* v_k_208_, lean_object* v_cleanupAnnotations_209_, lean_object* v_whnfType_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_216_; uint8_t v_whnfType_boxed_217_; lean_object* v_res_218_; 
v_cleanupAnnotations_boxed_216_ = lean_unbox(v_cleanupAnnotations_209_);
v_whnfType_boxed_217_ = lean_unbox(v_whnfType_210_);
v_res_218_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_type_206_, v_maxFVars_x3f_207_, v_k_208_, v_cleanupAnnotations_boxed_216_, v_whnfType_boxed_217_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
lean_dec(v___y_214_);
lean_dec_ref(v___y_213_);
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
return v_res_218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10(lean_object* v_00_u03b1_219_, lean_object* v_type_220_, lean_object* v_maxFVars_x3f_221_, lean_object* v_k_222_, uint8_t v_cleanupAnnotations_223_, uint8_t v_whnfType_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_type_220_, v_maxFVars_x3f_221_, v_k_222_, v_cleanupAnnotations_223_, v_whnfType_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___boxed(lean_object* v_00_u03b1_231_, lean_object* v_type_232_, lean_object* v_maxFVars_x3f_233_, lean_object* v_k_234_, lean_object* v_cleanupAnnotations_235_, lean_object* v_whnfType_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_242_; uint8_t v_whnfType_boxed_243_; lean_object* v_res_244_; 
v_cleanupAnnotations_boxed_242_ = lean_unbox(v_cleanupAnnotations_235_);
v_whnfType_boxed_243_ = lean_unbox(v_whnfType_236_);
v_res_244_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10(v_00_u03b1_231_, v_type_232_, v_maxFVars_x3f_233_, v_k_234_, v_cleanupAnnotations_boxed_242_, v_whnfType_boxed_243_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(lean_object* v_name_245_, lean_object* v_levelParams_246_, lean_object* v_type_247_, lean_object* v_value_248_, lean_object* v_hints_249_, lean_object* v___y_250_){
_start:
{
lean_object* v___x_252_; uint8_t v___y_254_; lean_object* v_env_262_; uint8_t v___x_263_; 
v___x_252_ = lean_st_ref_get(v___y_250_);
v_env_262_ = lean_ctor_get(v___x_252_, 0);
lean_inc_ref_n(v_env_262_, 2);
lean_dec(v___x_252_);
v___x_263_ = l_Lean_Environment_hasUnsafe(v_env_262_, v_type_247_);
if (v___x_263_ == 0)
{
uint8_t v___x_264_; 
v___x_264_ = l_Lean_Environment_hasUnsafe(v_env_262_, v_value_248_);
if (v___x_264_ == 0)
{
uint8_t v___x_265_; 
v___x_265_ = 1;
v___y_254_ = v___x_265_;
goto v___jp_253_;
}
else
{
goto v___jp_260_;
}
}
else
{
lean_dec_ref(v_env_262_);
goto v___jp_260_;
}
v___jp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
lean_inc(v_name_245_);
v___x_255_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_255_, 0, v_name_245_);
lean_ctor_set(v___x_255_, 1, v_levelParams_246_);
lean_ctor_set(v___x_255_, 2, v_type_247_);
v___x_256_ = lean_box(0);
v___x_257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_257_, 0, v_name_245_);
lean_ctor_set(v___x_257_, 1, v___x_256_);
v___x_258_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_258_, 0, v___x_255_);
lean_ctor_set(v___x_258_, 1, v_value_248_);
lean_ctor_set(v___x_258_, 2, v_hints_249_);
lean_ctor_set(v___x_258_, 3, v___x_257_);
lean_ctor_set_uint8(v___x_258_, sizeof(void*)*4, v___y_254_);
v___x_259_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_259_, 0, v___x_258_);
return v___x_259_;
}
v___jp_260_:
{
uint8_t v___x_261_; 
v___x_261_ = 0;
v___y_254_ = v___x_261_;
goto v___jp_253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg___boxed(lean_object* v_name_266_, lean_object* v_levelParams_267_, lean_object* v_type_268_, lean_object* v_value_269_, lean_object* v_hints_270_, lean_object* v___y_271_, lean_object* v___y_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_name_266_, v_levelParams_267_, v_type_268_, v_value_269_, v_hints_270_, v___y_271_);
lean_dec(v___y_271_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11(lean_object* v_name_274_, lean_object* v_levelParams_275_, lean_object* v_type_276_, lean_object* v_value_277_, lean_object* v_hints_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v___x_284_; 
v___x_284_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_name_274_, v_levelParams_275_, v_type_276_, v_value_277_, v_hints_278_, v___y_282_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___boxed(lean_object* v_name_285_, lean_object* v_levelParams_286_, lean_object* v_type_287_, lean_object* v_value_288_, lean_object* v_hints_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_){
_start:
{
lean_object* v_res_295_; 
v_res_295_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11(v_name_285_, v_levelParams_286_, v_type_287_, v_value_288_, v_hints_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_);
lean_dec(v___y_293_);
lean_dec_ref(v___y_292_);
lean_dec(v___y_291_);
lean_dec_ref(v___y_290_);
return v_res_295_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(lean_object* v___x_296_, lean_object* v_ism2_297_, lean_object* v_motive_298_, uint8_t v___x_299_, uint8_t v___x_300_, uint8_t v___x_301_, lean_object* v_a_302_, lean_object* v___f_303_, lean_object* v_zs1_304_, lean_object* v_val_305_, lean_object* v___x_306_, lean_object* v_indName_307_, lean_object* v_v_308_, lean_object* v___x_309_, lean_object* v_params_310_, lean_object* v___x_311_, lean_object* v_h_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_318_ = l_Array_append___redArg(v___x_296_, v_ism2_297_);
v___x_319_ = l_Lean_mkAppN(v_motive_298_, v___x_318_);
lean_dec_ref(v___x_318_);
v___x_320_ = l_Lean_Meta_mkLambdaFVars(v_ism2_297_, v___x_319_, v___x_299_, v___x_300_, v___x_299_, v___x_300_, v___x_301_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
if (lean_obj_tag(v___x_320_) == 0)
{
lean_object* v_a_321_; lean_object* v___x_322_; 
v_a_321_ = lean_ctor_get(v___x_320_, 0);
lean_inc(v_a_321_);
lean_dec_ref_known(v___x_320_, 1);
v___x_322_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_a_302_, v___f_303_, v___x_299_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
if (lean_obj_tag(v___x_322_) == 0)
{
lean_object* v_a_323_; lean_object* v___y_325_; lean_object* v___x_328_; uint8_t v___x_329_; 
v_a_323_ = lean_ctor_get(v___x_322_, 0);
lean_inc(v_a_323_);
lean_dec_ref_known(v___x_322_, 1);
v___x_328_ = l_Lean_InductiveVal_numCtors(v_val_305_);
v___x_329_ = lean_nat_dec_eq(v___x_328_, v___x_306_);
lean_dec(v___x_328_);
if (v___x_329_ == 0)
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
lean_dec(v___x_311_);
v___x_330_ = l_Lean_mkConstructorElimName(v_indName_307_, v_v_308_);
v___x_331_ = l_Lean_mkConst(v___x_330_, v___x_309_);
v___x_332_ = lean_mk_empty_array_with_capacity(v___x_306_);
v___x_333_ = lean_array_push(v___x_332_, v_a_321_);
v___x_334_ = l_Array_append___redArg(v_params_310_, v___x_333_);
lean_dec_ref(v___x_333_);
v___x_335_ = l_Array_append___redArg(v___x_334_, v_ism2_297_);
v___x_336_ = lean_unsigned_to_nat(2u);
v___x_337_ = lean_mk_empty_array_with_capacity(v___x_336_);
lean_inc_ref(v_h_312_);
v___x_338_ = lean_array_push(v___x_337_, v_h_312_);
v___x_339_ = lean_array_push(v___x_338_, v_a_323_);
v___x_340_ = l_Array_append___redArg(v___x_335_, v___x_339_);
lean_dec_ref(v___x_339_);
v___x_341_ = l_Lean_mkAppN(v___x_331_, v___x_340_);
lean_dec_ref(v___x_340_);
v___y_325_ = v___x_341_;
goto v___jp_324_;
}
else
{
lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; 
lean_dec(v_v_308_);
lean_dec(v_indName_307_);
v___x_342_ = l_Lean_mkConst(v___x_311_, v___x_309_);
v___x_343_ = lean_mk_empty_array_with_capacity(v___x_306_);
lean_inc_ref(v___x_343_);
v___x_344_ = lean_array_push(v___x_343_, v_a_321_);
v___x_345_ = l_Array_append___redArg(v_params_310_, v___x_344_);
lean_dec_ref(v___x_344_);
v___x_346_ = l_Array_append___redArg(v___x_345_, v_ism2_297_);
v___x_347_ = lean_array_push(v___x_343_, v_a_323_);
v___x_348_ = l_Array_append___redArg(v___x_346_, v___x_347_);
lean_dec_ref(v___x_347_);
v___x_349_ = l_Lean_mkAppN(v___x_342_, v___x_348_);
lean_dec_ref(v___x_348_);
v___y_325_ = v___x_349_;
goto v___jp_324_;
}
v___jp_324_:
{
lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_326_ = lean_array_push(v_zs1_304_, v_h_312_);
v___x_327_ = l_Lean_Meta_mkLambdaFVars(v___x_326_, v___y_325_, v___x_299_, v___x_300_, v___x_299_, v___x_300_, v___x_301_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
lean_dec_ref(v___x_326_);
return v___x_327_;
}
}
else
{
lean_dec(v_a_321_);
lean_dec_ref(v_h_312_);
lean_dec(v___x_311_);
lean_dec_ref(v_params_310_);
lean_dec(v___x_309_);
lean_dec(v_v_308_);
lean_dec(v_indName_307_);
lean_dec_ref(v_zs1_304_);
return v___x_322_;
}
}
else
{
lean_dec_ref(v_h_312_);
lean_dec(v___x_311_);
lean_dec_ref(v_params_310_);
lean_dec(v___x_309_);
lean_dec(v_v_308_);
lean_dec(v_indName_307_);
lean_dec_ref(v_zs1_304_);
lean_dec_ref(v___f_303_);
lean_dec_ref(v_a_302_);
return v___x_320_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_350_ = _args[0];
lean_object* v_ism2_351_ = _args[1];
lean_object* v_motive_352_ = _args[2];
lean_object* v___x_353_ = _args[3];
lean_object* v___x_354_ = _args[4];
lean_object* v___x_355_ = _args[5];
lean_object* v_a_356_ = _args[6];
lean_object* v___f_357_ = _args[7];
lean_object* v_zs1_358_ = _args[8];
lean_object* v_val_359_ = _args[9];
lean_object* v___x_360_ = _args[10];
lean_object* v_indName_361_ = _args[11];
lean_object* v_v_362_ = _args[12];
lean_object* v___x_363_ = _args[13];
lean_object* v_params_364_ = _args[14];
lean_object* v___x_365_ = _args[15];
lean_object* v_h_366_ = _args[16];
lean_object* v___y_367_ = _args[17];
lean_object* v___y_368_ = _args[18];
lean_object* v___y_369_ = _args[19];
lean_object* v___y_370_ = _args[20];
lean_object* v___y_371_ = _args[21];
_start:
{
uint8_t v___x_21901__boxed_372_; uint8_t v___x_21902__boxed_373_; uint8_t v___x_21903__boxed_374_; lean_object* v_res_375_; 
v___x_21901__boxed_372_ = lean_unbox(v___x_353_);
v___x_21902__boxed_373_ = lean_unbox(v___x_354_);
v___x_21903__boxed_374_ = lean_unbox(v___x_355_);
v_res_375_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1(v___x_350_, v_ism2_351_, v_motive_352_, v___x_21901__boxed_372_, v___x_21902__boxed_373_, v___x_21903__boxed_374_, v_a_356_, v___f_357_, v_zs1_358_, v_val_359_, v___x_360_, v_indName_361_, v_v_362_, v___x_363_, v_params_364_, v___x_365_, v_h_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec(v___x_360_);
lean_dec_ref(v_val_359_);
lean_dec_ref(v_ism2_351_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(lean_object* v___x_376_, lean_object* v_alts_377_, lean_object* v___x_378_, lean_object* v_zs1_379_, uint8_t v___x_380_, uint8_t v___x_381_, uint8_t v___x_382_, lean_object* v_zs2_383_, lean_object* v_x_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_){
_start:
{
lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_390_ = lean_array_get_borrowed(v___x_376_, v_alts_377_, v___x_378_);
v___x_391_ = l_Array_append___redArg(v_zs1_379_, v_zs2_383_);
lean_inc(v___x_390_);
v___x_392_ = l_Lean_mkAppN(v___x_390_, v___x_391_);
lean_dec_ref(v___x_391_);
v___x_393_ = l_Lean_Meta_mkLambdaFVars(v_zs2_383_, v___x_392_, v___x_380_, v___x_381_, v___x_380_, v___x_381_, v___x_382_, v___y_385_, v___y_386_, v___y_387_, v___y_388_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed(lean_object* v___x_394_, lean_object* v_alts_395_, lean_object* v___x_396_, lean_object* v_zs1_397_, lean_object* v___x_398_, lean_object* v___x_399_, lean_object* v___x_400_, lean_object* v_zs2_401_, lean_object* v_x_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
uint8_t v___x_22013__boxed_408_; uint8_t v___x_22014__boxed_409_; uint8_t v___x_22015__boxed_410_; lean_object* v_res_411_; 
v___x_22013__boxed_408_ = lean_unbox(v___x_398_);
v___x_22014__boxed_409_ = lean_unbox(v___x_399_);
v___x_22015__boxed_410_ = lean_unbox(v___x_400_);
v_res_411_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0(v___x_394_, v_alts_395_, v___x_396_, v_zs1_397_, v___x_22013__boxed_408_, v___x_22014__boxed_409_, v___x_22015__boxed_410_, v_zs2_401_, v_x_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec_ref(v_x_402_);
lean_dec_ref(v_zs2_401_);
lean_dec(v___x_396_);
lean_dec_ref(v_alts_395_);
lean_dec_ref(v___x_394_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(lean_object* v_name_412_, lean_object* v_type_413_, lean_object* v_k_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
uint8_t v___x_420_; uint8_t v___x_421_; lean_object* v___x_422_; 
v___x_420_ = 0;
v___x_421_ = 0;
v___x_422_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_name_412_, v___x_420_, v_type_413_, v_k_414_, v___x_421_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg___boxed(lean_object* v_name_423_, lean_object* v_type_424_, lean_object* v_k_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
lean_object* v_res_431_; 
v_res_431_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_name_423_, v_type_424_, v_k_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_);
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
lean_dec(v___y_427_);
lean_dec_ref(v___y_426_);
return v_res_431_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0(void){
_start:
{
lean_object* v___x_432_; lean_object* v_dummy_433_; 
v___x_432_ = lean_box(0);
v_dummy_433_ = l_Lean_Expr_sort___override(v___x_432_);
return v_dummy_433_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__5(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_440_ = lean_box(0);
v___x_441_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__4));
v___x_442_ = l_Lean_mkConst(v___x_441_, v___x_440_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2(lean_object* v___x_443_, lean_object* v_alts_444_, lean_object* v___x_445_, uint8_t v___x_446_, uint8_t v___x_447_, uint8_t v___x_448_, lean_object* v___x_449_, lean_object* v___x_450_, lean_object* v___x_451_, lean_object* v_ism2_452_, lean_object* v_motive_453_, lean_object* v_a_454_, lean_object* v_val_455_, lean_object* v_indName_456_, lean_object* v_v_457_, lean_object* v___x_458_, lean_object* v_params_459_, lean_object* v___x_460_, lean_object* v___x_461_, lean_object* v___x_462_, lean_object* v_zs1_463_, lean_object* v_ctorRet1_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___f_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_470_ = lean_box(v___x_446_);
v___x_471_ = lean_box(v___x_447_);
v___x_472_ = lean_box(v___x_448_);
lean_inc_ref(v_zs1_463_);
lean_inc(v___x_445_);
v___f_473_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__0___boxed), 14, 7);
lean_closure_set(v___f_473_, 0, v___x_443_);
lean_closure_set(v___f_473_, 1, v_alts_444_);
lean_closure_set(v___f_473_, 2, v___x_445_);
lean_closure_set(v___f_473_, 3, v_zs1_463_);
lean_closure_set(v___f_473_, 4, v___x_470_);
lean_closure_set(v___f_473_, 5, v___x_471_);
lean_closure_set(v___f_473_, 6, v___x_472_);
v___x_474_ = l_Lean_mkAppN(v___x_449_, v_zs1_463_);
lean_inc(v___y_468_);
lean_inc_ref(v___y_467_);
lean_inc(v___y_466_);
lean_inc_ref(v___y_465_);
v___x_475_ = lean_whnf(v_ctorRet1_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
if (lean_obj_tag(v___x_475_) == 0)
{
lean_object* v_a_476_; lean_object* v_dummy_477_; lean_object* v_nargs_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___f_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; 
v_a_476_ = lean_ctor_get(v___x_475_, 0);
lean_inc(v_a_476_);
lean_dec_ref_known(v___x_475_, 1);
v_dummy_477_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0);
v_nargs_478_ = l_Lean_Expr_getAppNumArgs(v_a_476_);
lean_inc(v_nargs_478_);
v___x_479_ = lean_mk_array(v_nargs_478_, v_dummy_477_);
v___x_480_ = lean_nat_sub(v_nargs_478_, v___x_450_);
lean_dec(v_nargs_478_);
v___x_481_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_476_, v___x_479_, v___x_480_);
v___x_482_ = lean_array_get_size(v___x_481_);
v___x_483_ = l_Array_toSubarray___redArg(v___x_481_, v___x_451_, v___x_482_);
v___x_484_ = l_Subarray_copy___redArg(v___x_483_);
v___x_485_ = lean_array_push(v___x_484_, v___x_474_);
v___x_486_ = lean_box(v___x_446_);
v___x_487_ = lean_box(v___x_447_);
v___x_488_ = lean_box(v___x_448_);
lean_inc(v___x_450_);
v___f_489_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__1___boxed), 22, 16);
lean_closure_set(v___f_489_, 0, v___x_485_);
lean_closure_set(v___f_489_, 1, v_ism2_452_);
lean_closure_set(v___f_489_, 2, v_motive_453_);
lean_closure_set(v___f_489_, 3, v___x_486_);
lean_closure_set(v___f_489_, 4, v___x_487_);
lean_closure_set(v___f_489_, 5, v___x_488_);
lean_closure_set(v___f_489_, 6, v_a_454_);
lean_closure_set(v___f_489_, 7, v___f_473_);
lean_closure_set(v___f_489_, 8, v_zs1_463_);
lean_closure_set(v___f_489_, 9, v_val_455_);
lean_closure_set(v___f_489_, 10, v___x_450_);
lean_closure_set(v___f_489_, 11, v_indName_456_);
lean_closure_set(v___f_489_, 12, v_v_457_);
lean_closure_set(v___f_489_, 13, v___x_458_);
lean_closure_set(v___f_489_, 14, v_params_459_);
lean_closure_set(v___f_489_, 15, v___x_460_);
v___x_490_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__2));
v___x_491_ = l_Lean_Level_ofNat(v___x_450_);
lean_dec(v___x_450_);
v___x_492_ = lean_box(0);
v___x_493_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_493_, 0, v___x_491_);
lean_ctor_set(v___x_493_, 1, v___x_492_);
v___x_494_ = l_Lean_mkConst(v___x_490_, v___x_493_);
v___x_495_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__5);
v___x_496_ = l_Lean_mkRawNatLit(v___x_445_);
v___x_497_ = l_Lean_mkApp3(v___x_494_, v___x_495_, v___x_461_, v___x_496_);
v___x_498_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v___x_462_, v___x_497_, v___f_489_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
return v___x_498_;
}
else
{
lean_dec_ref(v___x_474_);
lean_dec_ref(v___f_473_);
lean_dec_ref(v_zs1_463_);
lean_dec(v___x_462_);
lean_dec_ref(v___x_461_);
lean_dec(v___x_460_);
lean_dec_ref(v_params_459_);
lean_dec(v___x_458_);
lean_dec(v_v_457_);
lean_dec(v_indName_456_);
lean_dec_ref(v_val_455_);
lean_dec_ref(v_a_454_);
lean_dec_ref(v_motive_453_);
lean_dec_ref(v_ism2_452_);
lean_dec(v___x_451_);
lean_dec(v___x_450_);
lean_dec(v___x_445_);
return v___x_475_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_499_ = _args[0];
lean_object* v_alts_500_ = _args[1];
lean_object* v___x_501_ = _args[2];
lean_object* v___x_502_ = _args[3];
lean_object* v___x_503_ = _args[4];
lean_object* v___x_504_ = _args[5];
lean_object* v___x_505_ = _args[6];
lean_object* v___x_506_ = _args[7];
lean_object* v___x_507_ = _args[8];
lean_object* v_ism2_508_ = _args[9];
lean_object* v_motive_509_ = _args[10];
lean_object* v_a_510_ = _args[11];
lean_object* v_val_511_ = _args[12];
lean_object* v_indName_512_ = _args[13];
lean_object* v_v_513_ = _args[14];
lean_object* v___x_514_ = _args[15];
lean_object* v_params_515_ = _args[16];
lean_object* v___x_516_ = _args[17];
lean_object* v___x_517_ = _args[18];
lean_object* v___x_518_ = _args[19];
lean_object* v_zs1_519_ = _args[20];
lean_object* v_ctorRet1_520_ = _args[21];
lean_object* v___y_521_ = _args[22];
lean_object* v___y_522_ = _args[23];
lean_object* v___y_523_ = _args[24];
lean_object* v___y_524_ = _args[25];
lean_object* v___y_525_ = _args[26];
_start:
{
uint8_t v___x_22095__boxed_526_; uint8_t v___x_22096__boxed_527_; uint8_t v___x_22097__boxed_528_; lean_object* v_res_529_; 
v___x_22095__boxed_526_ = lean_unbox(v___x_502_);
v___x_22096__boxed_527_ = lean_unbox(v___x_503_);
v___x_22097__boxed_528_ = lean_unbox(v___x_504_);
v_res_529_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2(v___x_499_, v_alts_500_, v___x_501_, v___x_22095__boxed_526_, v___x_22096__boxed_527_, v___x_22097__boxed_528_, v___x_505_, v___x_506_, v___x_507_, v_ism2_508_, v_motive_509_, v_a_510_, v_val_511_, v_indName_512_, v_v_513_, v___x_514_, v_params_515_, v___x_516_, v___x_517_, v___x_518_, v_zs1_519_, v_ctorRet1_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_);
lean_dec(v___y_524_);
lean_dec_ref(v___y_523_);
lean_dec(v___y_522_);
lean_dec_ref(v___y_521_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(lean_object* v_tail_533_, lean_object* v_params_534_, lean_object* v_alts_535_, lean_object* v___x_536_, lean_object* v_ism2_537_, lean_object* v_motive_538_, lean_object* v_val_539_, lean_object* v_indName_540_, lean_object* v___x_541_, lean_object* v___x_542_, lean_object* v___x_543_, size_t v_sz_544_, size_t v_i_545_, lean_object* v_bs_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_){
_start:
{
uint8_t v___x_552_; 
v___x_552_ = lean_usize_dec_lt(v_i_545_, v_sz_544_);
if (v___x_552_ == 0)
{
lean_object* v___x_553_; 
lean_dec_ref(v___x_543_);
lean_dec(v___x_542_);
lean_dec(v___x_541_);
lean_dec(v_indName_540_);
lean_dec_ref(v_val_539_);
lean_dec_ref(v_motive_538_);
lean_dec_ref(v_ism2_537_);
lean_dec(v___x_536_);
lean_dec_ref(v_alts_535_);
lean_dec_ref(v_params_534_);
lean_dec(v_tail_533_);
v___x_553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_553_, 0, v_bs_546_);
return v___x_553_;
}
else
{
lean_object* v___x_554_; uint8_t v___x_555_; uint8_t v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v_v_559_; lean_object* v___x_560_; lean_object* v_bs_x27_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_554_ = l_Lean_instInhabitedExpr;
v___x_555_ = 0;
v___x_556_ = 1;
v___x_557_ = lean_unsigned_to_nat(1u);
v___x_558_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__1));
v_v_559_ = lean_array_uget(v_bs_546_, v_i_545_);
v___x_560_ = lean_unsigned_to_nat(0u);
v_bs_x27_561_ = lean_array_uset(v_bs_546_, v_i_545_, v___x_560_);
v___x_562_ = lean_usize_to_nat(v_i_545_);
lean_inc(v_tail_533_);
lean_inc(v_v_559_);
v___x_563_ = l_Lean_mkConst(v_v_559_, v_tail_533_);
v___x_564_ = l_Lean_mkAppN(v___x_563_, v_params_534_);
lean_inc(v___y_550_);
lean_inc_ref(v___y_549_);
lean_inc(v___y_548_);
lean_inc_ref(v___y_547_);
lean_inc_ref(v___x_564_);
v___x_565_ = lean_infer_type(v___x_564_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
if (lean_obj_tag(v___x_565_) == 0)
{
lean_object* v_a_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___f_570_; lean_object* v___x_571_; 
v_a_566_ = lean_ctor_get(v___x_565_, 0);
lean_inc_n(v_a_566_, 2);
lean_dec_ref_known(v___x_565_, 1);
v___x_567_ = lean_box(v___x_555_);
v___x_568_ = lean_box(v___x_552_);
v___x_569_ = lean_box(v___x_556_);
lean_inc_ref(v___x_543_);
lean_inc(v___x_542_);
lean_inc_ref(v_params_534_);
lean_inc(v___x_541_);
lean_inc(v_indName_540_);
lean_inc_ref(v_val_539_);
lean_inc_ref(v_motive_538_);
lean_inc_ref(v_ism2_537_);
lean_inc(v___x_536_);
lean_inc_ref(v_alts_535_);
v___f_570_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___boxed), 27, 20);
lean_closure_set(v___f_570_, 0, v___x_554_);
lean_closure_set(v___f_570_, 1, v_alts_535_);
lean_closure_set(v___f_570_, 2, v___x_562_);
lean_closure_set(v___f_570_, 3, v___x_567_);
lean_closure_set(v___f_570_, 4, v___x_568_);
lean_closure_set(v___f_570_, 5, v___x_569_);
lean_closure_set(v___f_570_, 6, v___x_564_);
lean_closure_set(v___f_570_, 7, v___x_557_);
lean_closure_set(v___f_570_, 8, v___x_536_);
lean_closure_set(v___f_570_, 9, v_ism2_537_);
lean_closure_set(v___f_570_, 10, v_motive_538_);
lean_closure_set(v___f_570_, 11, v_a_566_);
lean_closure_set(v___f_570_, 12, v_val_539_);
lean_closure_set(v___f_570_, 13, v_indName_540_);
lean_closure_set(v___f_570_, 14, v_v_559_);
lean_closure_set(v___f_570_, 15, v___x_541_);
lean_closure_set(v___f_570_, 16, v_params_534_);
lean_closure_set(v___f_570_, 17, v___x_542_);
lean_closure_set(v___f_570_, 18, v___x_543_);
lean_closure_set(v___f_570_, 19, v___x_558_);
v___x_571_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_a_566_, v___f_570_, v___x_555_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
if (lean_obj_tag(v___x_571_) == 0)
{
lean_object* v_a_572_; size_t v___x_573_; size_t v___x_574_; lean_object* v___x_575_; 
v_a_572_ = lean_ctor_get(v___x_571_, 0);
lean_inc(v_a_572_);
lean_dec_ref_known(v___x_571_, 1);
v___x_573_ = ((size_t)1ULL);
v___x_574_ = lean_usize_add(v_i_545_, v___x_573_);
v___x_575_ = lean_array_uset(v_bs_x27_561_, v_i_545_, v_a_572_);
v_i_545_ = v___x_574_;
v_bs_546_ = v___x_575_;
goto _start;
}
else
{
lean_object* v_a_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_584_; 
lean_dec_ref(v_bs_x27_561_);
lean_dec_ref(v___x_543_);
lean_dec(v___x_542_);
lean_dec(v___x_541_);
lean_dec(v_indName_540_);
lean_dec_ref(v_val_539_);
lean_dec_ref(v_motive_538_);
lean_dec_ref(v_ism2_537_);
lean_dec(v___x_536_);
lean_dec_ref(v_alts_535_);
lean_dec_ref(v_params_534_);
lean_dec(v_tail_533_);
v_a_577_ = lean_ctor_get(v___x_571_, 0);
v_isSharedCheck_584_ = !lean_is_exclusive(v___x_571_);
if (v_isSharedCheck_584_ == 0)
{
v___x_579_ = v___x_571_;
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_a_577_);
lean_dec(v___x_571_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_582_; 
if (v_isShared_580_ == 0)
{
v___x_582_ = v___x_579_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_a_577_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
}
}
else
{
lean_object* v_a_585_; lean_object* v___x_587_; uint8_t v_isShared_588_; uint8_t v_isSharedCheck_592_; 
lean_dec_ref(v___x_564_);
lean_dec(v___x_562_);
lean_dec_ref(v_bs_x27_561_);
lean_dec(v_v_559_);
lean_dec_ref(v___x_543_);
lean_dec(v___x_542_);
lean_dec(v___x_541_);
lean_dec(v_indName_540_);
lean_dec_ref(v_val_539_);
lean_dec_ref(v_motive_538_);
lean_dec_ref(v_ism2_537_);
lean_dec(v___x_536_);
lean_dec_ref(v_alts_535_);
lean_dec_ref(v_params_534_);
lean_dec(v_tail_533_);
v_a_585_ = lean_ctor_get(v___x_565_, 0);
v_isSharedCheck_592_ = !lean_is_exclusive(v___x_565_);
if (v_isSharedCheck_592_ == 0)
{
v___x_587_ = v___x_565_;
v_isShared_588_ = v_isSharedCheck_592_;
goto v_resetjp_586_;
}
else
{
lean_inc(v_a_585_);
lean_dec(v___x_565_);
v___x_587_ = lean_box(0);
v_isShared_588_ = v_isSharedCheck_592_;
goto v_resetjp_586_;
}
v_resetjp_586_:
{
lean_object* v___x_590_; 
if (v_isShared_588_ == 0)
{
v___x_590_ = v___x_587_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v_a_585_);
v___x_590_ = v_reuseFailAlloc_591_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
return v___x_590_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___boxed(lean_object** _args){
lean_object* v_tail_593_ = _args[0];
lean_object* v_params_594_ = _args[1];
lean_object* v_alts_595_ = _args[2];
lean_object* v___x_596_ = _args[3];
lean_object* v_ism2_597_ = _args[4];
lean_object* v_motive_598_ = _args[5];
lean_object* v_val_599_ = _args[6];
lean_object* v_indName_600_ = _args[7];
lean_object* v___x_601_ = _args[8];
lean_object* v___x_602_ = _args[9];
lean_object* v___x_603_ = _args[10];
lean_object* v_sz_604_ = _args[11];
lean_object* v_i_605_ = _args[12];
lean_object* v_bs_606_ = _args[13];
lean_object* v___y_607_ = _args[14];
lean_object* v___y_608_ = _args[15];
lean_object* v___y_609_ = _args[16];
lean_object* v___y_610_ = _args[17];
lean_object* v___y_611_ = _args[18];
_start:
{
size_t v_sz_boxed_612_; size_t v_i_boxed_613_; lean_object* v_res_614_; 
v_sz_boxed_612_ = lean_unbox_usize(v_sz_604_);
lean_dec(v_sz_604_);
v_i_boxed_613_ = lean_unbox_usize(v_i_605_);
lean_dec(v_i_605_);
v_res_614_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_593_, v_params_594_, v_alts_595_, v___x_596_, v_ism2_597_, v_motive_598_, v_val_599_, v_indName_600_, v___x_601_, v___x_602_, v___x_603_, v_sz_boxed_612_, v_i_boxed_613_, v_bs_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec(v___y_608_);
lean_dec_ref(v___y_607_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0(lean_object* v_motive_615_, lean_object* v___x_616_, lean_object* v_a_617_, lean_object* v_ism1_618_, uint8_t v___x_619_, uint8_t v___x_620_, uint8_t v___x_621_, lean_object* v_name_622_, lean_object* v___x_623_, lean_object* v_params_624_, lean_object* v___x_625_, lean_object* v_tail_626_, lean_object* v_alts_627_, lean_object* v_numParams_628_, lean_object* v_ism2_629_, lean_object* v_val_630_, lean_object* v_indName_631_, lean_object* v___x_632_, lean_object* v___x_633_, lean_object* v___x_634_, lean_object* v_heq_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; 
lean_inc_ref(v_motive_615_);
v___x_641_ = l_Lean_mkAppN(v_motive_615_, v___x_616_);
v___x_642_ = l_Lean_mkArrow(v_a_617_, v___x_641_, v___y_638_, v___y_639_);
if (lean_obj_tag(v___x_642_) == 0)
{
lean_object* v_a_643_; lean_object* v___x_644_; 
v_a_643_ = lean_ctor_get(v___x_642_, 0);
lean_inc(v_a_643_);
lean_dec_ref_known(v___x_642_, 1);
v___x_644_ = l_Lean_Meta_mkLambdaFVars(v_ism1_618_, v_a_643_, v___x_619_, v___x_620_, v___x_619_, v___x_620_, v___x_621_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
if (lean_obj_tag(v___x_644_) == 0)
{
lean_object* v_a_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; size_t v_sz_650_; size_t v___x_651_; lean_object* v___x_652_; 
v_a_645_ = lean_ctor_get(v___x_644_, 0);
lean_inc(v_a_645_);
lean_dec_ref_known(v___x_644_, 1);
lean_inc(v___x_623_);
v___x_646_ = l_Lean_mkConst(v_name_622_, v___x_623_);
v___x_647_ = l_Lean_mkAppN(v___x_646_, v_params_624_);
v___x_648_ = l_Lean_Expr_app___override(v___x_647_, v_a_645_);
v___x_649_ = l_Lean_mkAppN(v___x_648_, v_ism1_618_);
v_sz_650_ = lean_array_size(v___x_625_);
v___x_651_ = ((size_t)0ULL);
lean_inc_ref(v_motive_615_);
lean_inc_ref(v_ism2_629_);
lean_inc_ref(v_alts_627_);
lean_inc_ref(v_params_624_);
v___x_652_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_626_, v_params_624_, v_alts_627_, v_numParams_628_, v_ism2_629_, v_motive_615_, v_val_630_, v_indName_631_, v___x_623_, v___x_632_, v___x_633_, v_sz_650_, v___x_651_, v___x_625_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
if (lean_obj_tag(v___x_652_) == 0)
{
lean_object* v_a_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
v_a_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc(v_a_653_);
lean_dec_ref_known(v___x_652_, 1);
v___x_654_ = l_Lean_mkAppN(v___x_649_, v_a_653_);
lean_dec(v_a_653_);
lean_inc_ref(v_heq_635_);
v___x_655_ = l_Lean_Meta_mkEqSymm(v_heq_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
if (lean_obj_tag(v___x_655_) == 0)
{
lean_object* v_a_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v_a_656_ = lean_ctor_get(v___x_655_, 0);
lean_inc(v_a_656_);
lean_dec_ref_known(v___x_655_, 1);
v___x_657_ = l_Lean_Expr_app___override(v___x_654_, v_a_656_);
v___x_658_ = lean_mk_empty_array_with_capacity(v___x_634_);
lean_inc_ref(v___x_658_);
v___x_659_ = lean_array_push(v___x_658_, v_motive_615_);
v___x_660_ = l_Array_append___redArg(v_params_624_, v___x_659_);
lean_dec_ref(v___x_659_);
v___x_661_ = l_Array_append___redArg(v___x_660_, v_ism1_618_);
v___x_662_ = l_Array_append___redArg(v___x_661_, v_ism2_629_);
lean_dec_ref(v_ism2_629_);
v___x_663_ = lean_array_push(v___x_658_, v_heq_635_);
v___x_664_ = l_Array_append___redArg(v___x_662_, v___x_663_);
lean_dec_ref(v___x_663_);
v___x_665_ = l_Array_append___redArg(v___x_664_, v_alts_627_);
lean_dec_ref(v_alts_627_);
v___x_666_ = l_Lean_Meta_mkLambdaFVars(v___x_665_, v___x_657_, v___x_619_, v___x_620_, v___x_619_, v___x_620_, v___x_621_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
lean_dec_ref(v___x_665_);
return v___x_666_;
}
else
{
lean_dec_ref(v___x_654_);
lean_dec_ref(v_heq_635_);
lean_dec_ref(v_ism2_629_);
lean_dec_ref(v_alts_627_);
lean_dec_ref(v_params_624_);
lean_dec_ref(v_motive_615_);
return v___x_655_;
}
}
else
{
lean_object* v_a_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_674_; 
lean_dec_ref(v___x_649_);
lean_dec_ref(v_heq_635_);
lean_dec_ref(v_ism2_629_);
lean_dec_ref(v_alts_627_);
lean_dec_ref(v_params_624_);
lean_dec_ref(v_motive_615_);
v_a_667_ = lean_ctor_get(v___x_652_, 0);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_674_ == 0)
{
v___x_669_ = v___x_652_;
v_isShared_670_ = v_isSharedCheck_674_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_a_667_);
lean_dec(v___x_652_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_674_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
lean_object* v___x_672_; 
if (v_isShared_670_ == 0)
{
v___x_672_ = v___x_669_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_a_667_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
}
else
{
lean_dec_ref(v_heq_635_);
lean_dec_ref(v___x_633_);
lean_dec(v___x_632_);
lean_dec(v_indName_631_);
lean_dec_ref(v_val_630_);
lean_dec_ref(v_ism2_629_);
lean_dec(v_numParams_628_);
lean_dec_ref(v_alts_627_);
lean_dec(v_tail_626_);
lean_dec_ref(v___x_625_);
lean_dec_ref(v_params_624_);
lean_dec(v___x_623_);
lean_dec(v_name_622_);
lean_dec_ref(v_motive_615_);
return v___x_644_;
}
}
else
{
lean_dec_ref(v_heq_635_);
lean_dec_ref(v___x_633_);
lean_dec(v___x_632_);
lean_dec(v_indName_631_);
lean_dec_ref(v_val_630_);
lean_dec_ref(v_ism2_629_);
lean_dec(v_numParams_628_);
lean_dec_ref(v_alts_627_);
lean_dec(v_tail_626_);
lean_dec_ref(v___x_625_);
lean_dec_ref(v_params_624_);
lean_dec(v___x_623_);
lean_dec(v_name_622_);
lean_dec_ref(v_motive_615_);
return v___x_642_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__0___boxed(lean_object** _args){
lean_object* v_motive_675_ = _args[0];
lean_object* v___x_676_ = _args[1];
lean_object* v_a_677_ = _args[2];
lean_object* v_ism1_678_ = _args[3];
lean_object* v___x_679_ = _args[4];
lean_object* v___x_680_ = _args[5];
lean_object* v___x_681_ = _args[6];
lean_object* v_name_682_ = _args[7];
lean_object* v___x_683_ = _args[8];
lean_object* v_params_684_ = _args[9];
lean_object* v___x_685_ = _args[10];
lean_object* v_tail_686_ = _args[11];
lean_object* v_alts_687_ = _args[12];
lean_object* v_numParams_688_ = _args[13];
lean_object* v_ism2_689_ = _args[14];
lean_object* v_val_690_ = _args[15];
lean_object* v_indName_691_ = _args[16];
lean_object* v___x_692_ = _args[17];
lean_object* v___x_693_ = _args[18];
lean_object* v___x_694_ = _args[19];
lean_object* v_heq_695_ = _args[20];
lean_object* v___y_696_ = _args[21];
lean_object* v___y_697_ = _args[22];
lean_object* v___y_698_ = _args[23];
lean_object* v___y_699_ = _args[24];
lean_object* v___y_700_ = _args[25];
_start:
{
uint8_t v___x_22337__boxed_701_; uint8_t v___x_22338__boxed_702_; uint8_t v___x_22339__boxed_703_; lean_object* v_res_704_; 
v___x_22337__boxed_701_ = lean_unbox(v___x_679_);
v___x_22338__boxed_702_ = lean_unbox(v___x_680_);
v___x_22339__boxed_703_ = lean_unbox(v___x_681_);
v_res_704_ = l_Lean_mkCasesOnSameCtorHet___lam__0(v_motive_675_, v___x_676_, v_a_677_, v_ism1_678_, v___x_22337__boxed_701_, v___x_22338__boxed_702_, v___x_22339__boxed_703_, v_name_682_, v___x_683_, v_params_684_, v___x_685_, v_tail_686_, v_alts_687_, v_numParams_688_, v_ism2_689_, v_val_690_, v_indName_691_, v___x_692_, v___x_693_, v___x_694_, v_heq_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_);
lean_dec(v___y_699_);
lean_dec_ref(v___y_698_);
lean_dec(v___y_697_);
lean_dec_ref(v___y_696_);
lean_dec(v___x_694_);
lean_dec_ref(v_ism1_678_);
lean_dec_ref(v___x_676_);
return v_res_704_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1(lean_object* v_indName_705_, lean_object* v_tail_706_, lean_object* v_params_707_, lean_object* v_ism1_708_, lean_object* v_ism2_709_, lean_object* v_motive_710_, lean_object* v___x_711_, uint8_t v___x_712_, uint8_t v___x_713_, uint8_t v___x_714_, lean_object* v_name_715_, lean_object* v___x_716_, lean_object* v___x_717_, lean_object* v_numParams_718_, lean_object* v_val_719_, lean_object* v___x_720_, lean_object* v___x_721_, lean_object* v_alts_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
lean_inc(v_indName_705_);
v___x_728_ = l_Lean_mkCtorIdxName(v_indName_705_);
lean_inc(v_tail_706_);
v___x_729_ = l_Lean_mkConst(v___x_728_, v_tail_706_);
lean_inc_ref_n(v_params_707_, 2);
v___x_730_ = l_Array_append___redArg(v_params_707_, v_ism1_708_);
lean_inc_ref(v___x_729_);
v___x_731_ = l_Lean_mkAppN(v___x_729_, v___x_730_);
lean_dec_ref(v___x_730_);
v___x_732_ = l_Array_append___redArg(v_params_707_, v_ism2_709_);
v___x_733_ = l_Lean_mkAppN(v___x_729_, v___x_732_);
lean_dec_ref(v___x_732_);
lean_inc_ref(v___x_733_);
lean_inc_ref(v___x_731_);
v___x_734_ = l_Lean_Meta_mkEq(v___x_731_, v___x_733_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
if (lean_obj_tag(v___x_734_) == 0)
{
lean_object* v_a_735_; lean_object* v___x_736_; 
v_a_735_ = lean_ctor_get(v___x_734_, 0);
lean_inc(v_a_735_);
lean_dec_ref_known(v___x_734_, 1);
lean_inc_ref(v___x_733_);
v___x_736_ = l_Lean_Meta_mkEq(v___x_733_, v___x_731_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
if (lean_obj_tag(v___x_736_) == 0)
{
lean_object* v_a_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___f_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v_a_737_ = lean_ctor_get(v___x_736_, 0);
lean_inc(v_a_737_);
lean_dec_ref_known(v___x_736_, 1);
v___x_738_ = lean_box(v___x_712_);
v___x_739_ = lean_box(v___x_713_);
v___x_740_ = lean_box(v___x_714_);
v___f_741_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__0___boxed), 26, 20);
lean_closure_set(v___f_741_, 0, v_motive_710_);
lean_closure_set(v___f_741_, 1, v___x_711_);
lean_closure_set(v___f_741_, 2, v_a_737_);
lean_closure_set(v___f_741_, 3, v_ism1_708_);
lean_closure_set(v___f_741_, 4, v___x_738_);
lean_closure_set(v___f_741_, 5, v___x_739_);
lean_closure_set(v___f_741_, 6, v___x_740_);
lean_closure_set(v___f_741_, 7, v_name_715_);
lean_closure_set(v___f_741_, 8, v___x_716_);
lean_closure_set(v___f_741_, 9, v_params_707_);
lean_closure_set(v___f_741_, 10, v___x_717_);
lean_closure_set(v___f_741_, 11, v_tail_706_);
lean_closure_set(v___f_741_, 12, v_alts_722_);
lean_closure_set(v___f_741_, 13, v_numParams_718_);
lean_closure_set(v___f_741_, 14, v_ism2_709_);
lean_closure_set(v___f_741_, 15, v_val_719_);
lean_closure_set(v___f_741_, 16, v_indName_705_);
lean_closure_set(v___f_741_, 17, v___x_720_);
lean_closure_set(v___f_741_, 18, v___x_733_);
lean_closure_set(v___f_741_, 19, v___x_721_);
v___x_742_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__1));
v___x_743_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v___x_742_, v_a_735_, v___f_741_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
return v___x_743_;
}
else
{
lean_dec(v_a_735_);
lean_dec_ref(v___x_733_);
lean_dec_ref(v_alts_722_);
lean_dec(v___x_721_);
lean_dec(v___x_720_);
lean_dec_ref(v_val_719_);
lean_dec(v_numParams_718_);
lean_dec_ref(v___x_717_);
lean_dec(v___x_716_);
lean_dec(v_name_715_);
lean_dec_ref(v___x_711_);
lean_dec_ref(v_motive_710_);
lean_dec_ref(v_ism2_709_);
lean_dec_ref(v_ism1_708_);
lean_dec_ref(v_params_707_);
lean_dec(v_tail_706_);
lean_dec(v_indName_705_);
return v___x_736_;
}
}
else
{
lean_dec_ref(v___x_733_);
lean_dec_ref(v___x_731_);
lean_dec_ref(v_alts_722_);
lean_dec(v___x_721_);
lean_dec(v___x_720_);
lean_dec_ref(v_val_719_);
lean_dec(v_numParams_718_);
lean_dec_ref(v___x_717_);
lean_dec(v___x_716_);
lean_dec(v_name_715_);
lean_dec_ref(v___x_711_);
lean_dec_ref(v_motive_710_);
lean_dec_ref(v_ism2_709_);
lean_dec_ref(v_ism1_708_);
lean_dec_ref(v_params_707_);
lean_dec(v_tail_706_);
lean_dec(v_indName_705_);
return v___x_734_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__1___boxed(lean_object** _args){
lean_object* v_indName_744_ = _args[0];
lean_object* v_tail_745_ = _args[1];
lean_object* v_params_746_ = _args[2];
lean_object* v_ism1_747_ = _args[3];
lean_object* v_ism2_748_ = _args[4];
lean_object* v_motive_749_ = _args[5];
lean_object* v___x_750_ = _args[6];
lean_object* v___x_751_ = _args[7];
lean_object* v___x_752_ = _args[8];
lean_object* v___x_753_ = _args[9];
lean_object* v_name_754_ = _args[10];
lean_object* v___x_755_ = _args[11];
lean_object* v___x_756_ = _args[12];
lean_object* v_numParams_757_ = _args[13];
lean_object* v_val_758_ = _args[14];
lean_object* v___x_759_ = _args[15];
lean_object* v___x_760_ = _args[16];
lean_object* v_alts_761_ = _args[17];
lean_object* v___y_762_ = _args[18];
lean_object* v___y_763_ = _args[19];
lean_object* v___y_764_ = _args[20];
lean_object* v___y_765_ = _args[21];
lean_object* v___y_766_ = _args[22];
_start:
{
uint8_t v___x_22460__boxed_767_; uint8_t v___x_22461__boxed_768_; uint8_t v___x_22462__boxed_769_; lean_object* v_res_770_; 
v___x_22460__boxed_767_ = lean_unbox(v___x_751_);
v___x_22461__boxed_768_ = lean_unbox(v___x_752_);
v___x_22462__boxed_769_ = lean_unbox(v___x_753_);
v_res_770_ = l_Lean_mkCasesOnSameCtorHet___lam__1(v_indName_744_, v_tail_745_, v_params_746_, v_ism1_747_, v_ism2_748_, v_motive_749_, v___x_750_, v___x_22460__boxed_767_, v___x_22461__boxed_768_, v___x_22462__boxed_769_, v_name_754_, v___x_755_, v___x_756_, v_numParams_757_, v_val_758_, v___x_759_, v___x_760_, v_alts_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
lean_dec(v___y_765_);
lean_dec_ref(v___y_764_);
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0(lean_object* v___x_772_, lean_object* v_dummy_773_, lean_object* v___x_774_, lean_object* v___x_775_, lean_object* v___x_776_, lean_object* v_motive_777_, lean_object* v_zs1_778_, uint8_t v___x_779_, uint8_t v___x_780_, uint8_t v___x_781_, lean_object* v_v_782_, lean_object* v___x_783_, lean_object* v_zs2_784_, lean_object* v_ctorRet2_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_791_ = l_Lean_mkAppN(v___x_772_, v_zs2_784_);
lean_inc(v___y_789_);
lean_inc_ref(v___y_788_);
lean_inc(v___y_787_);
lean_inc_ref(v___y_786_);
v___x_792_ = lean_whnf(v_ctorRet2_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
if (lean_obj_tag(v___x_792_) == 0)
{
lean_object* v_a_793_; lean_object* v_nargs_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; 
v_a_793_ = lean_ctor_get(v___x_792_, 0);
lean_inc(v_a_793_);
lean_dec_ref_known(v___x_792_, 1);
v_nargs_794_ = l_Lean_Expr_getAppNumArgs(v_a_793_);
lean_inc(v_nargs_794_);
v___x_795_ = lean_mk_array(v_nargs_794_, v_dummy_773_);
v___x_796_ = lean_nat_sub(v_nargs_794_, v___x_774_);
lean_dec(v_nargs_794_);
v___x_797_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_793_, v___x_795_, v___x_796_);
v___x_798_ = lean_array_get_size(v___x_797_);
v___x_799_ = l_Array_toSubarray___redArg(v___x_797_, v___x_775_, v___x_798_);
v___x_800_ = l_Subarray_copy___redArg(v___x_799_);
v___x_801_ = lean_array_push(v___x_800_, v___x_791_);
v___x_802_ = l_Array_append___redArg(v___x_776_, v___x_801_);
lean_dec_ref(v___x_801_);
v___x_803_ = l_Lean_mkAppN(v_motive_777_, v___x_802_);
lean_dec_ref(v___x_802_);
v___x_804_ = l_Array_append___redArg(v_zs1_778_, v_zs2_784_);
v___x_805_ = l_Lean_Meta_mkForallFVars(v___x_804_, v___x_803_, v___x_779_, v___x_780_, v___x_780_, v___x_781_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
lean_dec_ref(v___x_804_);
if (lean_obj_tag(v___x_805_) == 0)
{
lean_object* v_a_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_825_; 
v_a_806_ = lean_ctor_get(v___x_805_, 0);
v_isSharedCheck_825_ = !lean_is_exclusive(v___x_805_);
if (v_isSharedCheck_825_ == 0)
{
v___x_808_ = v___x_805_;
v_isShared_809_ = v_isSharedCheck_825_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_a_806_);
lean_dec(v___x_805_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_825_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v___y_811_; 
if (lean_obj_tag(v_v_782_) == 1)
{
lean_object* v_str_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v_str_816_ = lean_ctor_get(v_v_782_, 1);
lean_inc_ref(v_str_816_);
lean_dec_ref_known(v_v_782_, 2);
v___x_817_ = lean_box(0);
v___x_818_ = l_Lean_Name_str___override(v___x_817_, v_str_816_);
v___y_811_ = v___x_818_;
goto v___jp_810_;
}
else
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; 
lean_dec(v_v_782_);
v___x_819_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0___closed__0));
v___x_820_ = lean_nat_add(v___x_783_, v___x_774_);
v___x_821_ = l_Nat_reprFast(v___x_820_);
lean_dec(v___x_820_);
v___x_822_ = lean_string_append(v___x_819_, v___x_821_);
lean_dec_ref(v___x_821_);
v___x_823_ = lean_box(0);
v___x_824_ = l_Lean_Name_str___override(v___x_823_, v___x_822_);
v___y_811_ = v___x_824_;
goto v___jp_810_;
}
v___jp_810_:
{
lean_object* v___x_812_; lean_object* v___x_814_; 
v___x_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_812_, 0, v___y_811_);
lean_ctor_set(v___x_812_, 1, v_a_806_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 0, v___x_812_);
v___x_814_ = v___x_808_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v___x_812_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
}
}
else
{
lean_object* v_a_826_; lean_object* v___x_828_; uint8_t v_isShared_829_; uint8_t v_isSharedCheck_833_; 
lean_dec(v_v_782_);
v_a_826_ = lean_ctor_get(v___x_805_, 0);
v_isSharedCheck_833_ = !lean_is_exclusive(v___x_805_);
if (v_isSharedCheck_833_ == 0)
{
v___x_828_ = v___x_805_;
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
else
{
lean_inc(v_a_826_);
lean_dec(v___x_805_);
v___x_828_ = lean_box(0);
v_isShared_829_ = v_isSharedCheck_833_;
goto v_resetjp_827_;
}
v_resetjp_827_:
{
lean_object* v___x_831_; 
if (v_isShared_829_ == 0)
{
v___x_831_ = v___x_828_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_832_; 
v_reuseFailAlloc_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_832_, 0, v_a_826_);
v___x_831_ = v_reuseFailAlloc_832_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
return v___x_831_;
}
}
}
}
else
{
lean_object* v_a_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_841_; 
lean_dec_ref(v___x_791_);
lean_dec(v_v_782_);
lean_dec_ref(v_zs1_778_);
lean_dec_ref(v_motive_777_);
lean_dec_ref(v___x_776_);
lean_dec(v___x_775_);
lean_dec_ref(v_dummy_773_);
v_a_834_ = lean_ctor_get(v___x_792_, 0);
v_isSharedCheck_841_ = !lean_is_exclusive(v___x_792_);
if (v_isSharedCheck_841_ == 0)
{
v___x_836_ = v___x_792_;
v_isShared_837_ = v_isSharedCheck_841_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_a_834_);
lean_dec(v___x_792_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_841_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_839_; 
if (v_isShared_837_ == 0)
{
v___x_839_ = v___x_836_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v_a_834_);
v___x_839_ = v_reuseFailAlloc_840_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
return v___x_839_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_842_ = _args[0];
lean_object* v_dummy_843_ = _args[1];
lean_object* v___x_844_ = _args[2];
lean_object* v___x_845_ = _args[3];
lean_object* v___x_846_ = _args[4];
lean_object* v_motive_847_ = _args[5];
lean_object* v_zs1_848_ = _args[6];
lean_object* v___x_849_ = _args[7];
lean_object* v___x_850_ = _args[8];
lean_object* v___x_851_ = _args[9];
lean_object* v_v_852_ = _args[10];
lean_object* v___x_853_ = _args[11];
lean_object* v_zs2_854_ = _args[12];
lean_object* v_ctorRet2_855_ = _args[13];
lean_object* v___y_856_ = _args[14];
lean_object* v___y_857_ = _args[15];
lean_object* v___y_858_ = _args[16];
lean_object* v___y_859_ = _args[17];
lean_object* v___y_860_ = _args[18];
_start:
{
uint8_t v___x_22544__boxed_861_; uint8_t v___x_22545__boxed_862_; uint8_t v___x_22546__boxed_863_; lean_object* v_res_864_; 
v___x_22544__boxed_861_ = lean_unbox(v___x_849_);
v___x_22545__boxed_862_ = lean_unbox(v___x_850_);
v___x_22546__boxed_863_ = lean_unbox(v___x_851_);
v_res_864_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0(v___x_842_, v_dummy_843_, v___x_844_, v___x_845_, v___x_846_, v_motive_847_, v_zs1_848_, v___x_22544__boxed_861_, v___x_22545__boxed_862_, v___x_22546__boxed_863_, v_v_852_, v___x_853_, v_zs2_854_, v_ctorRet2_855_, v___y_856_, v___y_857_, v___y_858_, v___y_859_);
lean_dec(v___y_859_);
lean_dec_ref(v___y_858_);
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec_ref(v_zs2_854_);
lean_dec(v___x_853_);
lean_dec(v___x_844_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__1(lean_object* v___x_865_, lean_object* v___x_866_, lean_object* v___x_867_, lean_object* v_motive_868_, uint8_t v___x_869_, uint8_t v___x_870_, uint8_t v___x_871_, lean_object* v_v_872_, lean_object* v___x_873_, lean_object* v_a_874_, lean_object* v_zs1_875_, lean_object* v_ctorRet1_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v___x_882_; lean_object* v___x_883_; 
lean_inc_ref(v___x_865_);
v___x_882_ = l_Lean_mkAppN(v___x_865_, v_zs1_875_);
lean_inc(v___y_880_);
lean_inc_ref(v___y_879_);
lean_inc(v___y_878_);
lean_inc_ref(v___y_877_);
v___x_883_ = lean_whnf(v_ctorRet1_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
if (lean_obj_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; lean_object* v_dummy_885_; lean_object* v_nargs_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___f_897_; lean_object* v___x_898_; 
v_a_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc(v_a_884_);
lean_dec_ref_known(v___x_883_, 1);
v_dummy_885_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___lam__2___closed__0);
v_nargs_886_ = l_Lean_Expr_getAppNumArgs(v_a_884_);
lean_inc(v_nargs_886_);
v___x_887_ = lean_mk_array(v_nargs_886_, v_dummy_885_);
v___x_888_ = lean_nat_sub(v_nargs_886_, v___x_866_);
lean_dec(v_nargs_886_);
v___x_889_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_884_, v___x_887_, v___x_888_);
v___x_890_ = lean_array_get_size(v___x_889_);
lean_inc(v___x_867_);
v___x_891_ = l_Array_toSubarray___redArg(v___x_889_, v___x_867_, v___x_890_);
v___x_892_ = l_Subarray_copy___redArg(v___x_891_);
v___x_893_ = lean_array_push(v___x_892_, v___x_882_);
v___x_894_ = lean_box(v___x_869_);
v___x_895_ = lean_box(v___x_870_);
v___x_896_ = lean_box(v___x_871_);
v___f_897_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0___boxed), 19, 12);
lean_closure_set(v___f_897_, 0, v___x_865_);
lean_closure_set(v___f_897_, 1, v_dummy_885_);
lean_closure_set(v___f_897_, 2, v___x_866_);
lean_closure_set(v___f_897_, 3, v___x_867_);
lean_closure_set(v___f_897_, 4, v___x_893_);
lean_closure_set(v___f_897_, 5, v_motive_868_);
lean_closure_set(v___f_897_, 6, v_zs1_875_);
lean_closure_set(v___f_897_, 7, v___x_894_);
lean_closure_set(v___f_897_, 8, v___x_895_);
lean_closure_set(v___f_897_, 9, v___x_896_);
lean_closure_set(v___f_897_, 10, v_v_872_);
lean_closure_set(v___f_897_, 11, v___x_873_);
v___x_898_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_a_874_, v___f_897_, v___x_869_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
return v___x_898_;
}
else
{
lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_906_; 
lean_dec_ref(v___x_882_);
lean_dec_ref(v_zs1_875_);
lean_dec_ref(v_a_874_);
lean_dec(v___x_873_);
lean_dec(v_v_872_);
lean_dec_ref(v_motive_868_);
lean_dec(v___x_867_);
lean_dec(v___x_866_);
lean_dec_ref(v___x_865_);
v_a_899_ = lean_ctor_get(v___x_883_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_906_ == 0)
{
v___x_901_ = v___x_883_;
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_dec(v___x_883_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_904_; 
if (v_isShared_902_ == 0)
{
v___x_904_ = v___x_901_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_a_899_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_907_ = _args[0];
lean_object* v___x_908_ = _args[1];
lean_object* v___x_909_ = _args[2];
lean_object* v_motive_910_ = _args[3];
lean_object* v___x_911_ = _args[4];
lean_object* v___x_912_ = _args[5];
lean_object* v___x_913_ = _args[6];
lean_object* v_v_914_ = _args[7];
lean_object* v___x_915_ = _args[8];
lean_object* v_a_916_ = _args[9];
lean_object* v_zs1_917_ = _args[10];
lean_object* v_ctorRet1_918_ = _args[11];
lean_object* v___y_919_ = _args[12];
lean_object* v___y_920_ = _args[13];
lean_object* v___y_921_ = _args[14];
lean_object* v___y_922_ = _args[15];
lean_object* v___y_923_ = _args[16];
_start:
{
uint8_t v___x_22685__boxed_924_; uint8_t v___x_22686__boxed_925_; uint8_t v___x_22687__boxed_926_; lean_object* v_res_927_; 
v___x_22685__boxed_924_ = lean_unbox(v___x_911_);
v___x_22686__boxed_925_ = lean_unbox(v___x_912_);
v___x_22687__boxed_926_ = lean_unbox(v___x_913_);
v_res_927_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__1(v___x_907_, v___x_908_, v___x_909_, v_motive_910_, v___x_22685__boxed_924_, v___x_22686__boxed_925_, v___x_22687__boxed_926_, v_v_914_, v___x_915_, v_a_916_, v_zs1_917_, v_ctorRet1_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg(lean_object* v_tail_928_, lean_object* v_params_929_, lean_object* v___x_930_, lean_object* v_motive_931_, size_t v_sz_932_, size_t v_i_933_, lean_object* v_bs_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_){
_start:
{
uint8_t v___x_940_; 
v___x_940_ = lean_usize_dec_lt(v_i_933_, v_sz_932_);
if (v___x_940_ == 0)
{
lean_object* v___x_941_; 
lean_dec_ref(v_motive_931_);
lean_dec(v___x_930_);
lean_dec(v_tail_928_);
v___x_941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_941_, 0, v_bs_934_);
return v___x_941_;
}
else
{
uint8_t v___x_942_; uint8_t v___x_943_; lean_object* v___x_944_; lean_object* v_v_945_; lean_object* v___x_946_; lean_object* v_bs_x27_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_942_ = 0;
v___x_943_ = 1;
v___x_944_ = lean_unsigned_to_nat(1u);
v_v_945_ = lean_array_uget(v_bs_934_, v_i_933_);
v___x_946_ = lean_unsigned_to_nat(0u);
v_bs_x27_947_ = lean_array_uset(v_bs_934_, v_i_933_, v___x_946_);
v___x_948_ = lean_usize_to_nat(v_i_933_);
lean_inc(v_tail_928_);
lean_inc(v_v_945_);
v___x_949_ = l_Lean_mkConst(v_v_945_, v_tail_928_);
v___x_950_ = l_Lean_mkAppN(v___x_949_, v_params_929_);
lean_inc(v___y_938_);
lean_inc_ref(v___y_937_);
lean_inc(v___y_936_);
lean_inc_ref(v___y_935_);
lean_inc_ref(v___x_950_);
v___x_951_ = lean_infer_type(v___x_950_, v___y_935_, v___y_936_, v___y_937_, v___y_938_);
if (lean_obj_tag(v___x_951_) == 0)
{
lean_object* v_a_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___f_956_; lean_object* v___x_957_; 
v_a_952_ = lean_ctor_get(v___x_951_, 0);
lean_inc_n(v_a_952_, 2);
lean_dec_ref_known(v___x_951_, 1);
v___x_953_ = lean_box(v___x_942_);
v___x_954_ = lean_box(v___x_940_);
v___x_955_ = lean_box(v___x_943_);
lean_inc_ref(v_motive_931_);
lean_inc(v___x_930_);
v___f_956_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__1___boxed), 17, 10);
lean_closure_set(v___f_956_, 0, v___x_950_);
lean_closure_set(v___f_956_, 1, v___x_944_);
lean_closure_set(v___f_956_, 2, v___x_930_);
lean_closure_set(v___f_956_, 3, v_motive_931_);
lean_closure_set(v___f_956_, 4, v___x_953_);
lean_closure_set(v___f_956_, 5, v___x_954_);
lean_closure_set(v___f_956_, 6, v___x_955_);
lean_closure_set(v___f_956_, 7, v_v_945_);
lean_closure_set(v___f_956_, 8, v___x_948_);
lean_closure_set(v___f_956_, 9, v_a_952_);
v___x_957_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_a_952_, v___f_956_, v___x_942_, v___y_935_, v___y_936_, v___y_937_, v___y_938_);
if (lean_obj_tag(v___x_957_) == 0)
{
lean_object* v_a_958_; size_t v___x_959_; size_t v___x_960_; lean_object* v___x_961_; 
v_a_958_ = lean_ctor_get(v___x_957_, 0);
lean_inc(v_a_958_);
lean_dec_ref_known(v___x_957_, 1);
v___x_959_ = ((size_t)1ULL);
v___x_960_ = lean_usize_add(v_i_933_, v___x_959_);
v___x_961_ = lean_array_uset(v_bs_x27_947_, v_i_933_, v_a_958_);
v_i_933_ = v___x_960_;
v_bs_934_ = v___x_961_;
goto _start;
}
else
{
lean_object* v_a_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_970_; 
lean_dec_ref(v_bs_x27_947_);
lean_dec_ref(v_motive_931_);
lean_dec(v___x_930_);
lean_dec(v_tail_928_);
v_a_963_ = lean_ctor_get(v___x_957_, 0);
v_isSharedCheck_970_ = !lean_is_exclusive(v___x_957_);
if (v_isSharedCheck_970_ == 0)
{
v___x_965_ = v___x_957_;
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_a_963_);
lean_dec(v___x_957_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_970_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v___x_968_; 
if (v_isShared_966_ == 0)
{
v___x_968_ = v___x_965_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_969_; 
v_reuseFailAlloc_969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_969_, 0, v_a_963_);
v___x_968_ = v_reuseFailAlloc_969_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
return v___x_968_;
}
}
}
}
else
{
lean_object* v_a_971_; lean_object* v___x_973_; uint8_t v_isShared_974_; uint8_t v_isSharedCheck_978_; 
lean_dec_ref(v___x_950_);
lean_dec(v___x_948_);
lean_dec_ref(v_bs_x27_947_);
lean_dec(v_v_945_);
lean_dec_ref(v_motive_931_);
lean_dec(v___x_930_);
lean_dec(v_tail_928_);
v_a_971_ = lean_ctor_get(v___x_951_, 0);
v_isSharedCheck_978_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_978_ == 0)
{
v___x_973_ = v___x_951_;
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
else
{
lean_inc(v_a_971_);
lean_dec(v___x_951_);
v___x_973_ = lean_box(0);
v_isShared_974_ = v_isSharedCheck_978_;
goto v_resetjp_972_;
}
v_resetjp_972_:
{
lean_object* v___x_976_; 
if (v_isShared_974_ == 0)
{
v___x_976_ = v___x_973_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_a_971_);
v___x_976_ = v_reuseFailAlloc_977_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
return v___x_976_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___boxed(lean_object* v_tail_979_, lean_object* v_params_980_, lean_object* v___x_981_, lean_object* v_motive_982_, lean_object* v_sz_983_, lean_object* v_i_984_, lean_object* v_bs_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_){
_start:
{
size_t v_sz_boxed_991_; size_t v_i_boxed_992_; lean_object* v_res_993_; 
v_sz_boxed_991_ = lean_unbox_usize(v_sz_983_);
lean_dec(v_sz_983_);
v_i_boxed_992_ = lean_unbox_usize(v_i_984_);
lean_dec(v_i_984_);
v_res_993_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg(v_tail_979_, v_params_980_, v___x_981_, v_motive_982_, v_sz_boxed_991_, v_i_boxed_992_, v_bs_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_);
lean_dec(v___y_989_);
lean_dec_ref(v___y_988_);
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
lean_dec_ref(v_params_980_);
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__15(size_t v_sz_994_, size_t v_i_995_, lean_object* v_bs_996_){
_start:
{
uint8_t v___x_997_; 
v___x_997_ = lean_usize_dec_lt(v_i_995_, v_sz_994_);
if (v___x_997_ == 0)
{
return v_bs_996_;
}
else
{
lean_object* v_v_998_; lean_object* v_fst_999_; lean_object* v_snd_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1016_; 
v_v_998_ = lean_array_uget(v_bs_996_, v_i_995_);
v_fst_999_ = lean_ctor_get(v_v_998_, 0);
v_snd_1000_ = lean_ctor_get(v_v_998_, 1);
v_isSharedCheck_1016_ = !lean_is_exclusive(v_v_998_);
if (v_isSharedCheck_1016_ == 0)
{
v___x_1002_ = v_v_998_;
v_isShared_1003_ = v_isSharedCheck_1016_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_snd_1000_);
lean_inc(v_fst_999_);
lean_dec(v_v_998_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1016_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1004_; lean_object* v_bs_x27_1005_; uint8_t v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1009_; 
v___x_1004_ = lean_unsigned_to_nat(0u);
v_bs_x27_1005_ = lean_array_uset(v_bs_996_, v_i_995_, v___x_1004_);
v___x_1006_ = 0;
v___x_1007_ = lean_box(v___x_1006_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 0, v___x_1007_);
v___x_1009_ = v___x_1002_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v___x_1007_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v_snd_1000_);
v___x_1009_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
lean_object* v___x_1010_; size_t v___x_1011_; size_t v___x_1012_; lean_object* v___x_1013_; 
v___x_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1010_, 0, v_fst_999_);
lean_ctor_set(v___x_1010_, 1, v___x_1009_);
v___x_1011_ = ((size_t)1ULL);
v___x_1012_ = lean_usize_add(v_i_995_, v___x_1011_);
v___x_1013_ = lean_array_uset(v_bs_x27_1005_, v_i_995_, v___x_1010_);
v_i_995_ = v___x_1012_;
v_bs_996_ = v___x_1013_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__15___boxed(lean_object* v_sz_1017_, lean_object* v_i_1018_, lean_object* v_bs_1019_){
_start:
{
size_t v_sz_boxed_1020_; size_t v_i_boxed_1021_; lean_object* v_res_1022_; 
v_sz_boxed_1020_ = lean_unbox_usize(v_sz_1017_);
lean_dec(v_sz_1017_);
v_i_boxed_1021_ = lean_unbox_usize(v_i_1018_);
lean_dec(v_i_1018_);
v_res_1022_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__15(v_sz_boxed_1020_, v_i_boxed_1021_, v_bs_1019_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__0(lean_object* v___x_1023_, lean_object* v___x_1024_, lean_object* v_a_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
lean_object* v___x_21579__overap_1031_; lean_object* v___x_1032_; 
v___x_21579__overap_1031_ = l_instInhabitedOfMonad___redArg(v___x_1023_, v___x_1024_);
lean_inc(v___y_1029_);
lean_inc_ref(v___y_1028_);
lean_inc(v___y_1027_);
lean_inc_ref(v___y_1026_);
v___x_1032_ = lean_apply_5(v___x_21579__overap_1031_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, lean_box(0));
return v___x_1032_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__0___boxed(lean_object* v___x_1033_, lean_object* v___x_1034_, lean_object* v_a_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__0(v___x_1033_, v___x_1034_, v_a_1035_, v___y_1036_, v___y_1037_, v___y_1038_, v___y_1039_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec(v___y_1037_);
lean_dec_ref(v___y_1036_);
lean_dec_ref(v_a_1035_);
return v_res_1041_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__0(void){
_start:
{
lean_object* v___x_1042_; 
v___x_1042_ = l_instMonadEIO___redArg();
return v___x_1042_;
}
}
static lean_object* _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__0, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__0_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__0);
v___x_1044_ = l_StateRefT_x27_instMonad___redArg(v___x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__1___boxed(lean_object* v_acc_1049_, lean_object* v_declInfos_1050_, lean_object* v_k_1051_, lean_object* v_kind_1052_, lean_object* v_x_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
uint8_t v_kind_boxed_1059_; lean_object* v_res_1060_; 
v_kind_boxed_1059_ = lean_unbox(v_kind_1052_);
v_res_1060_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__1(v_acc_1049_, v_declInfos_1050_, v_k_1051_, v_kind_boxed_1059_, v_x_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23(lean_object* v_declInfos_1061_, lean_object* v_k_1062_, uint8_t v_kind_1063_, lean_object* v_acc_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v___x_1070_; lean_object* v_toApplicative_1071_; lean_object* v_toFunctor_1072_; lean_object* v_toSeq_1073_; lean_object* v_toSeqLeft_1074_; lean_object* v_toSeqRight_1075_; lean_object* v___f_1076_; lean_object* v___f_1077_; lean_object* v___f_1078_; lean_object* v___f_1079_; lean_object* v___x_1080_; lean_object* v___f_1081_; lean_object* v___f_1082_; lean_object* v___f_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v_toApplicative_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1137_; 
v___x_1070_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1);
v_toApplicative_1071_ = lean_ctor_get(v___x_1070_, 0);
v_toFunctor_1072_ = lean_ctor_get(v_toApplicative_1071_, 0);
v_toSeq_1073_ = lean_ctor_get(v_toApplicative_1071_, 2);
v_toSeqLeft_1074_ = lean_ctor_get(v_toApplicative_1071_, 3);
v_toSeqRight_1075_ = lean_ctor_get(v_toApplicative_1071_, 4);
v___f_1076_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__2));
v___f_1077_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__3));
lean_inc_ref_n(v_toFunctor_1072_, 2);
v___f_1078_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1078_, 0, v_toFunctor_1072_);
v___f_1079_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1079_, 0, v_toFunctor_1072_);
v___x_1080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1080_, 0, v___f_1078_);
lean_ctor_set(v___x_1080_, 1, v___f_1079_);
lean_inc(v_toSeqRight_1075_);
v___f_1081_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1081_, 0, v_toSeqRight_1075_);
lean_inc(v_toSeqLeft_1074_);
v___f_1082_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1082_, 0, v_toSeqLeft_1074_);
lean_inc(v_toSeq_1073_);
v___f_1083_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1083_, 0, v_toSeq_1073_);
v___x_1084_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1080_);
lean_ctor_set(v___x_1084_, 1, v___f_1076_);
lean_ctor_set(v___x_1084_, 2, v___f_1083_);
lean_ctor_set(v___x_1084_, 3, v___f_1082_);
lean_ctor_set(v___x_1084_, 4, v___f_1081_);
v___x_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___x_1084_);
lean_ctor_set(v___x_1085_, 1, v___f_1077_);
v___x_1086_ = l_StateRefT_x27_instMonad___redArg(v___x_1085_);
v_toApplicative_1087_ = lean_ctor_get(v___x_1086_, 0);
v_isSharedCheck_1137_ = !lean_is_exclusive(v___x_1086_);
if (v_isSharedCheck_1137_ == 0)
{
lean_object* v_unused_1138_; 
v_unused_1138_ = lean_ctor_get(v___x_1086_, 1);
lean_dec(v_unused_1138_);
v___x_1089_ = v___x_1086_;
v_isShared_1090_ = v_isSharedCheck_1137_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_toApplicative_1087_);
lean_dec(v___x_1086_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1137_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v_toFunctor_1091_; lean_object* v_toSeq_1092_; lean_object* v_toSeqLeft_1093_; lean_object* v_toSeqRight_1094_; lean_object* v___x_1096_; uint8_t v_isShared_1097_; uint8_t v_isSharedCheck_1135_; 
v_toFunctor_1091_ = lean_ctor_get(v_toApplicative_1087_, 0);
v_toSeq_1092_ = lean_ctor_get(v_toApplicative_1087_, 2);
v_toSeqLeft_1093_ = lean_ctor_get(v_toApplicative_1087_, 3);
v_toSeqRight_1094_ = lean_ctor_get(v_toApplicative_1087_, 4);
v_isSharedCheck_1135_ = !lean_is_exclusive(v_toApplicative_1087_);
if (v_isSharedCheck_1135_ == 0)
{
lean_object* v_unused_1136_; 
v_unused_1136_ = lean_ctor_get(v_toApplicative_1087_, 1);
lean_dec(v_unused_1136_);
v___x_1096_ = v_toApplicative_1087_;
v_isShared_1097_ = v_isSharedCheck_1135_;
goto v_resetjp_1095_;
}
else
{
lean_inc(v_toSeqRight_1094_);
lean_inc(v_toSeqLeft_1093_);
lean_inc(v_toSeq_1092_);
lean_inc(v_toFunctor_1091_);
lean_dec(v_toApplicative_1087_);
v___x_1096_ = lean_box(0);
v_isShared_1097_ = v_isSharedCheck_1135_;
goto v_resetjp_1095_;
}
v_resetjp_1095_:
{
lean_object* v___f_1098_; lean_object* v___f_1099_; lean_object* v___f_1100_; lean_object* v___f_1101_; lean_object* v___x_1102_; lean_object* v___f_1103_; lean_object* v___f_1104_; lean_object* v___f_1105_; lean_object* v___x_1107_; 
v___f_1098_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__4));
v___f_1099_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__5));
lean_inc_ref(v_toFunctor_1091_);
v___f_1100_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1100_, 0, v_toFunctor_1091_);
v___f_1101_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1101_, 0, v_toFunctor_1091_);
v___x_1102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1102_, 0, v___f_1100_);
lean_ctor_set(v___x_1102_, 1, v___f_1101_);
v___f_1103_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1103_, 0, v_toSeqRight_1094_);
v___f_1104_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1104_, 0, v_toSeqLeft_1093_);
v___f_1105_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1105_, 0, v_toSeq_1092_);
if (v_isShared_1097_ == 0)
{
lean_ctor_set(v___x_1096_, 4, v___f_1103_);
lean_ctor_set(v___x_1096_, 3, v___f_1104_);
lean_ctor_set(v___x_1096_, 2, v___f_1105_);
lean_ctor_set(v___x_1096_, 1, v___f_1098_);
lean_ctor_set(v___x_1096_, 0, v___x_1102_);
v___x_1107_ = v___x_1096_;
goto v_reusejp_1106_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v___x_1102_);
lean_ctor_set(v_reuseFailAlloc_1134_, 1, v___f_1098_);
lean_ctor_set(v_reuseFailAlloc_1134_, 2, v___f_1105_);
lean_ctor_set(v_reuseFailAlloc_1134_, 3, v___f_1104_);
lean_ctor_set(v_reuseFailAlloc_1134_, 4, v___f_1103_);
v___x_1107_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1106_;
}
v_reusejp_1106_:
{
lean_object* v___x_1109_; 
if (v_isShared_1090_ == 0)
{
lean_ctor_set(v___x_1089_, 1, v___f_1099_);
lean_ctor_set(v___x_1089_, 0, v___x_1107_);
v___x_1109_ = v___x_1089_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v___x_1107_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v___f_1099_);
v___x_1109_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; uint8_t v___x_1112_; 
v___x_1110_ = lean_array_get_size(v_acc_1064_);
v___x_1111_ = lean_array_get_size(v_declInfos_1061_);
v___x_1112_ = lean_nat_dec_lt(v___x_1110_, v___x_1111_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; 
lean_dec_ref(v___x_1109_);
lean_dec_ref(v_declInfos_1061_);
lean_inc(v___y_1068_);
lean_inc_ref(v___y_1067_);
lean_inc(v___y_1066_);
lean_inc_ref(v___y_1065_);
v___x_1113_ = lean_apply_6(v_k_1062_, v_acc_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, lean_box(0));
return v___x_1113_;
}
else
{
lean_object* v___x_1114_; uint8_t v___x_1115_; lean_object* v___x_1116_; lean_object* v___f_1117_; lean_object* v___f_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v_snd_1123_; lean_object* v_fst_1124_; lean_object* v_fst_1125_; lean_object* v_snd_1126_; lean_object* v___x_1127_; lean_object* v___f_1128_; lean_object* v___x_1129_; 
v___x_1114_ = lean_box(0);
v___x_1115_ = 0;
v___x_1116_ = l_Lean_instInhabitedExpr;
v___f_1117_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1117_, 0, v___x_1109_);
lean_closure_set(v___f_1117_, 1, v___x_1116_);
v___f_1118_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1118_, 0, v___f_1117_);
v___x_1119_ = lean_box(v___x_1115_);
v___x_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1119_);
lean_ctor_set(v___x_1120_, 1, v___f_1118_);
v___x_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1121_, 0, v___x_1114_);
lean_ctor_set(v___x_1121_, 1, v___x_1120_);
v___x_1122_ = lean_array_get(v___x_1121_, v_declInfos_1061_, v___x_1110_);
lean_dec_ref_known(v___x_1121_, 2);
v_snd_1123_ = lean_ctor_get(v___x_1122_, 1);
lean_inc(v_snd_1123_);
v_fst_1124_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_fst_1124_);
lean_dec(v___x_1122_);
v_fst_1125_ = lean_ctor_get(v_snd_1123_, 0);
lean_inc(v_fst_1125_);
v_snd_1126_ = lean_ctor_get(v_snd_1123_, 1);
lean_inc(v_snd_1126_);
lean_dec(v_snd_1123_);
v___x_1127_ = lean_box(v_kind_1063_);
lean_inc_ref(v_acc_1064_);
v___f_1128_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__1___boxed), 10, 4);
lean_closure_set(v___f_1128_, 0, v_acc_1064_);
lean_closure_set(v___f_1128_, 1, v_declInfos_1061_);
lean_closure_set(v___f_1128_, 2, v_k_1062_);
lean_closure_set(v___f_1128_, 3, v___x_1127_);
lean_inc(v___y_1068_);
lean_inc_ref(v___y_1067_);
lean_inc(v___y_1066_);
lean_inc_ref(v___y_1065_);
v___x_1129_ = lean_apply_6(v_snd_1126_, v_acc_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, lean_box(0));
if (lean_obj_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; uint8_t v___x_1131_; lean_object* v___x_1132_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1130_);
lean_dec_ref_known(v___x_1129_, 1);
v___x_1131_ = lean_unbox(v_fst_1125_);
lean_dec(v_fst_1125_);
v___x_1132_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_fst_1124_, v___x_1131_, v_a_1130_, v___f_1128_, v_kind_1063_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
return v___x_1132_;
}
else
{
lean_dec_ref(v___f_1128_);
lean_dec(v_fst_1125_);
lean_dec(v_fst_1124_);
return v___x_1129_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__1(lean_object* v_acc_1139_, lean_object* v_declInfos_1140_, lean_object* v_k_1141_, uint8_t v_kind_1142_, lean_object* v_x_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1149_ = lean_array_push(v_acc_1139_, v_x_1143_);
v___x_1150_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23(v_declInfos_1140_, v_k_1141_, v_kind_1142_, v___x_1149_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___boxed(lean_object* v_declInfos_1151_, lean_object* v_k_1152_, lean_object* v_kind_1153_, lean_object* v_acc_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
uint8_t v_kind_boxed_1160_; lean_object* v_res_1161_; 
v_kind_boxed_1160_ = lean_unbox(v_kind_1153_);
v_res_1161_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23(v_declInfos_1151_, v_k_1152_, v_kind_boxed_1160_, v_acc_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
return v_res_1161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16(lean_object* v_declInfos_1164_, lean_object* v_k_1165_, uint8_t v_kind_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_){
_start:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; 
v___x_1172_ = ((lean_object*)(l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16___closed__0));
v___x_1173_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23(v_declInfos_1164_, v_k_1165_, v_kind_1166_, v___x_1172_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
return v___x_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16___boxed(lean_object* v_declInfos_1174_, lean_object* v_k_1175_, lean_object* v_kind_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
uint8_t v_kind_boxed_1182_; lean_object* v_res_1183_; 
v_kind_boxed_1182_ = lean_unbox(v_kind_1176_);
v_res_1183_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16(v_declInfos_1174_, v_k_1175_, v_kind_boxed_1182_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
return v_res_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10(lean_object* v_declInfos_1184_, lean_object* v_k_1185_, uint8_t v_kind_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_){
_start:
{
size_t v_sz_1192_; size_t v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; 
v_sz_1192_ = lean_array_size(v_declInfos_1184_);
v___x_1193_ = ((size_t)0ULL);
v___x_1194_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__15(v_sz_1192_, v___x_1193_, v_declInfos_1184_);
v___x_1195_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16(v___x_1194_, v_k_1185_, v_kind_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_);
return v___x_1195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10___boxed(lean_object* v_declInfos_1196_, lean_object* v_k_1197_, lean_object* v_kind_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
uint8_t v_kind_boxed_1204_; lean_object* v_res_1205_; 
v_kind_boxed_1204_ = lean_unbox(v_kind_1198_);
v_res_1205_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10(v_declInfos_1196_, v_k_1197_, v_kind_boxed_1204_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9___lam__0(lean_object* v_snd_1206_, lean_object* v_x_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1213_, 0, v_snd_1206_);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9___lam__0___boxed(lean_object* v_snd_1214_, lean_object* v_x_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9___lam__0(v_snd_1214_, v_x_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec_ref(v_x_1215_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9(size_t v_sz_1222_, size_t v_i_1223_, lean_object* v_bs_1224_){
_start:
{
uint8_t v___x_1225_; 
v___x_1225_ = lean_usize_dec_lt(v_i_1223_, v_sz_1222_);
if (v___x_1225_ == 0)
{
return v_bs_1224_;
}
else
{
lean_object* v_v_1226_; lean_object* v_fst_1227_; lean_object* v_snd_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1242_; 
v_v_1226_ = lean_array_uget(v_bs_1224_, v_i_1223_);
v_fst_1227_ = lean_ctor_get(v_v_1226_, 0);
v_snd_1228_ = lean_ctor_get(v_v_1226_, 1);
v_isSharedCheck_1242_ = !lean_is_exclusive(v_v_1226_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1230_ = v_v_1226_;
v_isShared_1231_ = v_isSharedCheck_1242_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_snd_1228_);
lean_inc(v_fst_1227_);
lean_dec(v_v_1226_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1242_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1232_; lean_object* v_bs_x27_1233_; lean_object* v___f_1234_; lean_object* v___x_1236_; 
v___x_1232_ = lean_unsigned_to_nat(0u);
v_bs_x27_1233_ = lean_array_uset(v_bs_1224_, v_i_1223_, v___x_1232_);
v___f_1234_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1234_, 0, v_snd_1228_);
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 1, v___f_1234_);
v___x_1236_ = v___x_1230_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_fst_1227_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v___f_1234_);
v___x_1236_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
size_t v___x_1237_; size_t v___x_1238_; lean_object* v___x_1239_; 
v___x_1237_ = ((size_t)1ULL);
v___x_1238_ = lean_usize_add(v_i_1223_, v___x_1237_);
v___x_1239_ = lean_array_uset(v_bs_x27_1233_, v_i_1223_, v___x_1236_);
v_i_1223_ = v___x_1238_;
v_bs_1224_ = v___x_1239_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9___boxed(lean_object* v_sz_1243_, lean_object* v_i_1244_, lean_object* v_bs_1245_){
_start:
{
size_t v_sz_boxed_1246_; size_t v_i_boxed_1247_; lean_object* v_res_1248_; 
v_sz_boxed_1246_ = lean_unbox_usize(v_sz_1243_);
lean_dec(v_sz_1243_);
v_i_boxed_1247_ = lean_unbox_usize(v_i_1244_);
lean_dec(v_i_1244_);
v_res_1248_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9(v_sz_boxed_1246_, v_i_boxed_1247_, v_bs_1245_);
return v_res_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8(lean_object* v_declInfos_1249_, lean_object* v_k_1250_, uint8_t v_kind_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
size_t v_sz_1257_; size_t v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; 
v_sz_1257_ = lean_array_size(v_declInfos_1249_);
v___x_1258_ = ((size_t)0ULL);
v___x_1259_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9(v_sz_1257_, v___x_1258_, v_declInfos_1249_);
v___x_1260_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10(v___x_1259_, v_k_1250_, v_kind_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8___boxed(lean_object* v_declInfos_1261_, lean_object* v_k_1262_, lean_object* v_kind_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
uint8_t v_kind_boxed_1269_; lean_object* v_res_1270_; 
v_kind_boxed_1269_ = lean_unbox(v_kind_1263_);
v_res_1270_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8(v_declInfos_1261_, v_k_1262_, v_kind_boxed_1269_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
lean_dec(v___y_1265_);
lean_dec_ref(v___y_1264_);
return v_res_1270_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2(lean_object* v_ctors_1271_, lean_object* v_indName_1272_, lean_object* v_tail_1273_, lean_object* v_params_1274_, lean_object* v_ism1_1275_, lean_object* v_ism2_1276_, lean_object* v___x_1277_, uint8_t v___x_1278_, uint8_t v___x_1279_, uint8_t v___x_1280_, lean_object* v_name_1281_, lean_object* v___x_1282_, lean_object* v_numParams_1283_, lean_object* v_val_1284_, lean_object* v___x_1285_, lean_object* v___x_1286_, lean_object* v_motive_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___f_1297_; size_t v_sz_1298_; size_t v___x_1299_; lean_object* v___x_1300_; 
v___x_1293_ = lean_array_mk(v_ctors_1271_);
v___x_1294_ = lean_box(v___x_1278_);
v___x_1295_ = lean_box(v___x_1279_);
v___x_1296_ = lean_box(v___x_1280_);
lean_inc(v_numParams_1283_);
lean_inc_ref(v___x_1293_);
lean_inc_ref(v_motive_1287_);
lean_inc_ref(v_params_1274_);
lean_inc(v_tail_1273_);
v___f_1297_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__1___boxed), 23, 17);
lean_closure_set(v___f_1297_, 0, v_indName_1272_);
lean_closure_set(v___f_1297_, 1, v_tail_1273_);
lean_closure_set(v___f_1297_, 2, v_params_1274_);
lean_closure_set(v___f_1297_, 3, v_ism1_1275_);
lean_closure_set(v___f_1297_, 4, v_ism2_1276_);
lean_closure_set(v___f_1297_, 5, v_motive_1287_);
lean_closure_set(v___f_1297_, 6, v___x_1277_);
lean_closure_set(v___f_1297_, 7, v___x_1294_);
lean_closure_set(v___f_1297_, 8, v___x_1295_);
lean_closure_set(v___f_1297_, 9, v___x_1296_);
lean_closure_set(v___f_1297_, 10, v_name_1281_);
lean_closure_set(v___f_1297_, 11, v___x_1282_);
lean_closure_set(v___f_1297_, 12, v___x_1293_);
lean_closure_set(v___f_1297_, 13, v_numParams_1283_);
lean_closure_set(v___f_1297_, 14, v_val_1284_);
lean_closure_set(v___f_1297_, 15, v___x_1285_);
lean_closure_set(v___f_1297_, 16, v___x_1286_);
v_sz_1298_ = lean_array_size(v___x_1293_);
v___x_1299_ = ((size_t)0ULL);
v___x_1300_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg(v_tail_1273_, v_params_1274_, v_numParams_1283_, v_motive_1287_, v_sz_1298_, v___x_1299_, v___x_1293_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_);
lean_dec_ref(v_params_1274_);
if (lean_obj_tag(v___x_1300_) == 0)
{
lean_object* v_a_1301_; uint8_t v___x_1302_; lean_object* v___x_1303_; 
v_a_1301_ = lean_ctor_get(v___x_1300_, 0);
lean_inc(v_a_1301_);
lean_dec_ref_known(v___x_1300_, 1);
v___x_1302_ = 0;
v___x_1303_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8(v_a_1301_, v___f_1297_, v___x_1302_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_);
return v___x_1303_;
}
else
{
lean_object* v_a_1304_; lean_object* v___x_1306_; uint8_t v_isShared_1307_; uint8_t v_isSharedCheck_1311_; 
lean_dec_ref(v___f_1297_);
v_a_1304_ = lean_ctor_get(v___x_1300_, 0);
v_isSharedCheck_1311_ = !lean_is_exclusive(v___x_1300_);
if (v_isSharedCheck_1311_ == 0)
{
v___x_1306_ = v___x_1300_;
v_isShared_1307_ = v_isSharedCheck_1311_;
goto v_resetjp_1305_;
}
else
{
lean_inc(v_a_1304_);
lean_dec(v___x_1300_);
v___x_1306_ = lean_box(0);
v_isShared_1307_ = v_isSharedCheck_1311_;
goto v_resetjp_1305_;
}
v_resetjp_1305_:
{
lean_object* v___x_1309_; 
if (v_isShared_1307_ == 0)
{
v___x_1309_ = v___x_1306_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_a_1304_);
v___x_1309_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
return v___x_1309_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__2___boxed(lean_object** _args){
lean_object* v_ctors_1312_ = _args[0];
lean_object* v_indName_1313_ = _args[1];
lean_object* v_tail_1314_ = _args[2];
lean_object* v_params_1315_ = _args[3];
lean_object* v_ism1_1316_ = _args[4];
lean_object* v_ism2_1317_ = _args[5];
lean_object* v___x_1318_ = _args[6];
lean_object* v___x_1319_ = _args[7];
lean_object* v___x_1320_ = _args[8];
lean_object* v___x_1321_ = _args[9];
lean_object* v_name_1322_ = _args[10];
lean_object* v___x_1323_ = _args[11];
lean_object* v_numParams_1324_ = _args[12];
lean_object* v_val_1325_ = _args[13];
lean_object* v___x_1326_ = _args[14];
lean_object* v___x_1327_ = _args[15];
lean_object* v_motive_1328_ = _args[16];
lean_object* v___y_1329_ = _args[17];
lean_object* v___y_1330_ = _args[18];
lean_object* v___y_1331_ = _args[19];
lean_object* v___y_1332_ = _args[20];
lean_object* v___y_1333_ = _args[21];
_start:
{
uint8_t v___x_23220__boxed_1334_; uint8_t v___x_23221__boxed_1335_; uint8_t v___x_23222__boxed_1336_; lean_object* v_res_1337_; 
v___x_23220__boxed_1334_ = lean_unbox(v___x_1319_);
v___x_23221__boxed_1335_ = lean_unbox(v___x_1320_);
v___x_23222__boxed_1336_ = lean_unbox(v___x_1321_);
v_res_1337_ = l_Lean_mkCasesOnSameCtorHet___lam__2(v_ctors_1312_, v_indName_1313_, v_tail_1314_, v_params_1315_, v_ism1_1316_, v_ism2_1317_, v___x_1318_, v___x_23220__boxed_1334_, v___x_23221__boxed_1335_, v___x_23222__boxed_1336_, v_name_1322_, v___x_1323_, v_numParams_1324_, v_val_1325_, v___x_1326_, v___x_1327_, v_motive_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_);
lean_dec(v___y_1332_);
lean_dec_ref(v___y_1331_);
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3(lean_object* v_ism1_1341_, lean_object* v_head_1342_, lean_object* v_ctors_1343_, lean_object* v_indName_1344_, lean_object* v_tail_1345_, lean_object* v_params_1346_, lean_object* v_name_1347_, lean_object* v___x_1348_, lean_object* v_numParams_1349_, lean_object* v_val_1350_, lean_object* v___x_1351_, lean_object* v___x_1352_, lean_object* v_ism2_1353_, lean_object* v_x_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; uint8_t v___x_1362_; uint8_t v___x_1363_; uint8_t v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___f_1368_; lean_object* v___x_1369_; 
lean_inc_ref(v_ism1_1341_);
v___x_1360_ = l_Array_append___redArg(v_ism1_1341_, v_ism2_1353_);
v___x_1361_ = l_Lean_mkSort(v_head_1342_);
v___x_1362_ = 0;
v___x_1363_ = 1;
v___x_1364_ = 1;
v___x_1365_ = lean_box(v___x_1362_);
v___x_1366_ = lean_box(v___x_1363_);
v___x_1367_ = lean_box(v___x_1364_);
lean_inc_ref(v___x_1360_);
v___f_1368_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__2___boxed), 22, 16);
lean_closure_set(v___f_1368_, 0, v_ctors_1343_);
lean_closure_set(v___f_1368_, 1, v_indName_1344_);
lean_closure_set(v___f_1368_, 2, v_tail_1345_);
lean_closure_set(v___f_1368_, 3, v_params_1346_);
lean_closure_set(v___f_1368_, 4, v_ism1_1341_);
lean_closure_set(v___f_1368_, 5, v_ism2_1353_);
lean_closure_set(v___f_1368_, 6, v___x_1360_);
lean_closure_set(v___f_1368_, 7, v___x_1365_);
lean_closure_set(v___f_1368_, 8, v___x_1366_);
lean_closure_set(v___f_1368_, 9, v___x_1367_);
lean_closure_set(v___f_1368_, 10, v_name_1347_);
lean_closure_set(v___f_1368_, 11, v___x_1348_);
lean_closure_set(v___f_1368_, 12, v_numParams_1349_);
lean_closure_set(v___f_1368_, 13, v_val_1350_);
lean_closure_set(v___f_1368_, 14, v___x_1351_);
lean_closure_set(v___f_1368_, 15, v___x_1352_);
v___x_1369_ = l_Lean_Meta_mkForallFVars(v___x_1360_, v___x_1361_, v___x_1362_, v___x_1363_, v___x_1363_, v___x_1364_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
lean_dec_ref(v___x_1360_);
if (lean_obj_tag(v___x_1369_) == 0)
{
lean_object* v_a_1370_; lean_object* v___x_1371_; uint8_t v___x_1372_; lean_object* v___x_1373_; 
v_a_1370_ = lean_ctor_get(v___x_1369_, 0);
lean_inc(v_a_1370_);
lean_dec_ref_known(v___x_1369_, 1);
v___x_1371_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1));
v___x_1372_ = 0;
v___x_1373_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_1371_, v___x_1364_, v_a_1370_, v___f_1368_, v___x_1372_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
return v___x_1373_;
}
else
{
lean_dec_ref(v___f_1368_);
return v___x_1369_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__3___boxed(lean_object** _args){
lean_object* v_ism1_1374_ = _args[0];
lean_object* v_head_1375_ = _args[1];
lean_object* v_ctors_1376_ = _args[2];
lean_object* v_indName_1377_ = _args[3];
lean_object* v_tail_1378_ = _args[4];
lean_object* v_params_1379_ = _args[5];
lean_object* v_name_1380_ = _args[6];
lean_object* v___x_1381_ = _args[7];
lean_object* v_numParams_1382_ = _args[8];
lean_object* v_val_1383_ = _args[9];
lean_object* v___x_1384_ = _args[10];
lean_object* v___x_1385_ = _args[11];
lean_object* v_ism2_1386_ = _args[12];
lean_object* v_x_1387_ = _args[13];
lean_object* v___y_1388_ = _args[14];
lean_object* v___y_1389_ = _args[15];
lean_object* v___y_1390_ = _args[16];
lean_object* v___y_1391_ = _args[17];
lean_object* v___y_1392_ = _args[18];
_start:
{
lean_object* v_res_1393_; 
v_res_1393_ = l_Lean_mkCasesOnSameCtorHet___lam__3(v_ism1_1374_, v_head_1375_, v_ctors_1376_, v_indName_1377_, v_tail_1378_, v_params_1379_, v_name_1380_, v___x_1381_, v_numParams_1382_, v_val_1383_, v___x_1384_, v___x_1385_, v_ism2_1386_, v_x_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
lean_dec(v___y_1389_);
lean_dec_ref(v___y_1388_);
lean_dec_ref(v_x_1387_);
return v_res_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4(lean_object* v_head_1394_, lean_object* v_ctors_1395_, lean_object* v_indName_1396_, lean_object* v_tail_1397_, lean_object* v_params_1398_, lean_object* v_name_1399_, lean_object* v___x_1400_, lean_object* v_numParams_1401_, lean_object* v_val_1402_, lean_object* v___x_1403_, lean_object* v___x_1404_, lean_object* v_t_1405_, lean_object* v___x_1406_, lean_object* v_ism1_1407_, lean_object* v_x_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
lean_object* v___f_1414_; uint8_t v___x_1415_; lean_object* v___x_1416_; 
v___f_1414_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__3___boxed), 19, 12);
lean_closure_set(v___f_1414_, 0, v_ism1_1407_);
lean_closure_set(v___f_1414_, 1, v_head_1394_);
lean_closure_set(v___f_1414_, 2, v_ctors_1395_);
lean_closure_set(v___f_1414_, 3, v_indName_1396_);
lean_closure_set(v___f_1414_, 4, v_tail_1397_);
lean_closure_set(v___f_1414_, 5, v_params_1398_);
lean_closure_set(v___f_1414_, 6, v_name_1399_);
lean_closure_set(v___f_1414_, 7, v___x_1400_);
lean_closure_set(v___f_1414_, 8, v_numParams_1401_);
lean_closure_set(v___f_1414_, 9, v_val_1402_);
lean_closure_set(v___f_1414_, 10, v___x_1403_);
lean_closure_set(v___f_1414_, 11, v___x_1404_);
v___x_1415_ = 0;
v___x_1416_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_t_1405_, v___x_1406_, v___f_1414_, v___x_1415_, v___x_1415_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
return v___x_1416_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__4___boxed(lean_object** _args){
lean_object* v_head_1417_ = _args[0];
lean_object* v_ctors_1418_ = _args[1];
lean_object* v_indName_1419_ = _args[2];
lean_object* v_tail_1420_ = _args[3];
lean_object* v_params_1421_ = _args[4];
lean_object* v_name_1422_ = _args[5];
lean_object* v___x_1423_ = _args[6];
lean_object* v_numParams_1424_ = _args[7];
lean_object* v_val_1425_ = _args[8];
lean_object* v___x_1426_ = _args[9];
lean_object* v___x_1427_ = _args[10];
lean_object* v_t_1428_ = _args[11];
lean_object* v___x_1429_ = _args[12];
lean_object* v_ism1_1430_ = _args[13];
lean_object* v_x_1431_ = _args[14];
lean_object* v___y_1432_ = _args[15];
lean_object* v___y_1433_ = _args[16];
lean_object* v___y_1434_ = _args[17];
lean_object* v___y_1435_ = _args[18];
lean_object* v___y_1436_ = _args[19];
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Lean_mkCasesOnSameCtorHet___lam__4(v_head_1417_, v_ctors_1418_, v_indName_1419_, v_tail_1420_, v_params_1421_, v_name_1422_, v___x_1423_, v_numParams_1424_, v_val_1425_, v___x_1426_, v___x_1427_, v_t_1428_, v___x_1429_, v_ism1_1430_, v_x_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec_ref(v_x_1431_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5(lean_object* v_numIndices_1438_, lean_object* v___x_1439_, lean_object* v_head_1440_, lean_object* v_ctors_1441_, lean_object* v_indName_1442_, lean_object* v_tail_1443_, lean_object* v_params_1444_, lean_object* v_name_1445_, lean_object* v___x_1446_, lean_object* v_numParams_1447_, lean_object* v_val_1448_, lean_object* v___x_1449_, lean_object* v_x_1450_, lean_object* v_t_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___f_1459_; uint8_t v___x_1460_; lean_object* v___x_1461_; 
v___x_1457_ = lean_nat_add(v_numIndices_1438_, v___x_1439_);
v___x_1458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
lean_inc_ref(v___x_1458_);
lean_inc_ref(v_t_1451_);
v___f_1459_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__4___boxed), 20, 13);
lean_closure_set(v___f_1459_, 0, v_head_1440_);
lean_closure_set(v___f_1459_, 1, v_ctors_1441_);
lean_closure_set(v___f_1459_, 2, v_indName_1442_);
lean_closure_set(v___f_1459_, 3, v_tail_1443_);
lean_closure_set(v___f_1459_, 4, v_params_1444_);
lean_closure_set(v___f_1459_, 5, v_name_1445_);
lean_closure_set(v___f_1459_, 6, v___x_1446_);
lean_closure_set(v___f_1459_, 7, v_numParams_1447_);
lean_closure_set(v___f_1459_, 8, v_val_1448_);
lean_closure_set(v___f_1459_, 9, v___x_1449_);
lean_closure_set(v___f_1459_, 10, v___x_1439_);
lean_closure_set(v___f_1459_, 11, v_t_1451_);
lean_closure_set(v___f_1459_, 12, v___x_1458_);
v___x_1460_ = 0;
v___x_1461_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_t_1451_, v___x_1458_, v___f_1459_, v___x_1460_, v___x_1460_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__5___boxed(lean_object** _args){
lean_object* v_numIndices_1462_ = _args[0];
lean_object* v___x_1463_ = _args[1];
lean_object* v_head_1464_ = _args[2];
lean_object* v_ctors_1465_ = _args[3];
lean_object* v_indName_1466_ = _args[4];
lean_object* v_tail_1467_ = _args[5];
lean_object* v_params_1468_ = _args[6];
lean_object* v_name_1469_ = _args[7];
lean_object* v___x_1470_ = _args[8];
lean_object* v_numParams_1471_ = _args[9];
lean_object* v_val_1472_ = _args[10];
lean_object* v___x_1473_ = _args[11];
lean_object* v_x_1474_ = _args[12];
lean_object* v_t_1475_ = _args[13];
lean_object* v___y_1476_ = _args[14];
lean_object* v___y_1477_ = _args[15];
lean_object* v___y_1478_ = _args[16];
lean_object* v___y_1479_ = _args[17];
lean_object* v___y_1480_ = _args[18];
_start:
{
lean_object* v_res_1481_; 
v_res_1481_ = l_Lean_mkCasesOnSameCtorHet___lam__5(v_numIndices_1462_, v___x_1463_, v_head_1464_, v_ctors_1465_, v_indName_1466_, v_tail_1467_, v_params_1468_, v_name_1469_, v___x_1470_, v_numParams_1471_, v_val_1472_, v___x_1473_, v_x_1474_, v_t_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_);
lean_dec(v___y_1479_);
lean_dec_ref(v___y_1478_);
lean_dec(v___y_1477_);
lean_dec_ref(v___y_1476_);
lean_dec_ref(v_x_1474_);
lean_dec(v_numIndices_1462_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6(lean_object* v_numIndices_1484_, lean_object* v_head_1485_, lean_object* v_ctors_1486_, lean_object* v_indName_1487_, lean_object* v_tail_1488_, lean_object* v_name_1489_, lean_object* v___x_1490_, lean_object* v_numParams_1491_, lean_object* v_val_1492_, lean_object* v___x_1493_, lean_object* v_params_1494_, lean_object* v_t_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v___x_1501_; lean_object* v___f_1502_; lean_object* v___x_1503_; uint8_t v___x_1504_; lean_object* v___x_1505_; 
v___x_1501_ = lean_unsigned_to_nat(1u);
v___f_1502_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__5___boxed), 19, 12);
lean_closure_set(v___f_1502_, 0, v_numIndices_1484_);
lean_closure_set(v___f_1502_, 1, v___x_1501_);
lean_closure_set(v___f_1502_, 2, v_head_1485_);
lean_closure_set(v___f_1502_, 3, v_ctors_1486_);
lean_closure_set(v___f_1502_, 4, v_indName_1487_);
lean_closure_set(v___f_1502_, 5, v_tail_1488_);
lean_closure_set(v___f_1502_, 6, v_params_1494_);
lean_closure_set(v___f_1502_, 7, v_name_1489_);
lean_closure_set(v___f_1502_, 8, v___x_1490_);
lean_closure_set(v___f_1502_, 9, v_numParams_1491_);
lean_closure_set(v___f_1502_, 10, v_val_1492_);
lean_closure_set(v___f_1502_, 11, v___x_1493_);
v___x_1503_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0));
v___x_1504_ = 0;
v___x_1505_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_t_1495_, v___x_1503_, v___f_1502_, v___x_1504_, v___x_1504_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_);
return v___x_1505_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__6___boxed(lean_object** _args){
lean_object* v_numIndices_1506_ = _args[0];
lean_object* v_head_1507_ = _args[1];
lean_object* v_ctors_1508_ = _args[2];
lean_object* v_indName_1509_ = _args[3];
lean_object* v_tail_1510_ = _args[4];
lean_object* v_name_1511_ = _args[5];
lean_object* v___x_1512_ = _args[6];
lean_object* v_numParams_1513_ = _args[7];
lean_object* v_val_1514_ = _args[8];
lean_object* v___x_1515_ = _args[9];
lean_object* v_params_1516_ = _args[10];
lean_object* v_t_1517_ = _args[11];
lean_object* v___y_1518_ = _args[12];
lean_object* v___y_1519_ = _args[13];
lean_object* v___y_1520_ = _args[14];
lean_object* v___y_1521_ = _args[15];
lean_object* v___y_1522_ = _args[16];
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l_Lean_mkCasesOnSameCtorHet___lam__6(v_numIndices_1506_, v_head_1507_, v_ctors_1508_, v_indName_1509_, v_tail_1510_, v_name_1511_, v___x_1512_, v_numParams_1513_, v_val_1514_, v___x_1515_, v_params_1516_, v_t_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
lean_dec_ref(v___y_1518_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7(lean_object* v_a_1524_, lean_object* v_declName_1525_, lean_object* v_levelParams_1526_, uint8_t v___x_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_){
_start:
{
lean_object* v___x_1533_; 
lean_inc(v___y_1531_);
lean_inc_ref(v___y_1530_);
lean_inc_ref(v_a_1524_);
v___x_1533_ = lean_infer_type(v_a_1524_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_);
if (lean_obj_tag(v___x_1533_) == 0)
{
lean_object* v_a_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v_a_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1545_; 
v_a_1534_ = lean_ctor_get(v___x_1533_, 0);
lean_inc(v_a_1534_);
lean_dec_ref_known(v___x_1533_, 1);
v___x_1535_ = lean_box(1);
v___x_1536_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_declName_1525_, v_levelParams_1526_, v_a_1534_, v_a_1524_, v___x_1535_, v___y_1531_);
v_a_1537_ = lean_ctor_get(v___x_1536_, 0);
v_isSharedCheck_1545_ = !lean_is_exclusive(v___x_1536_);
if (v_isSharedCheck_1545_ == 0)
{
v___x_1539_ = v___x_1536_;
v_isShared_1540_ = v_isSharedCheck_1545_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_a_1537_);
lean_dec(v___x_1536_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1545_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1542_; 
if (v_isShared_1540_ == 0)
{
lean_ctor_set_tag(v___x_1539_, 1);
v___x_1542_ = v___x_1539_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v_a_1537_);
v___x_1542_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
lean_object* v___x_1543_; 
v___x_1543_ = l_Lean_addDecl(v___x_1542_, v___x_1527_, v___y_1530_, v___y_1531_);
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
return v___x_1543_;
}
}
}
else
{
lean_object* v_a_1546_; lean_object* v___x_1548_; uint8_t v_isShared_1549_; uint8_t v_isSharedCheck_1553_; 
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
lean_dec(v_levelParams_1526_);
lean_dec(v_declName_1525_);
lean_dec_ref(v_a_1524_);
v_a_1546_ = lean_ctor_get(v___x_1533_, 0);
v_isSharedCheck_1553_ = !lean_is_exclusive(v___x_1533_);
if (v_isSharedCheck_1553_ == 0)
{
v___x_1548_ = v___x_1533_;
v_isShared_1549_ = v_isSharedCheck_1553_;
goto v_resetjp_1547_;
}
else
{
lean_inc(v_a_1546_);
lean_dec(v___x_1533_);
v___x_1548_ = lean_box(0);
v_isShared_1549_ = v_isSharedCheck_1553_;
goto v_resetjp_1547_;
}
v_resetjp_1547_:
{
lean_object* v___x_1551_; 
if (v_isShared_1549_ == 0)
{
v___x_1551_ = v___x_1548_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_a_1546_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___lam__7___boxed(lean_object* v_a_1554_, lean_object* v_declName_1555_, lean_object* v_levelParams_1556_, lean_object* v___x_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
uint8_t v___x_23508__boxed_1563_; lean_object* v_res_1564_; 
v___x_23508__boxed_1563_ = lean_unbox(v___x_1557_);
v_res_1564_ = l_Lean_mkCasesOnSameCtorHet___lam__7(v_a_1554_, v_declName_1555_, v_levelParams_1556_, v___x_23508__boxed_1563_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
return v_res_1564_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(lean_object* v_a_1565_, lean_object* v_a_1566_){
_start:
{
if (lean_obj_tag(v_a_1565_) == 0)
{
lean_object* v___x_1567_; 
v___x_1567_ = l_List_reverse___redArg(v_a_1566_);
return v___x_1567_;
}
else
{
lean_object* v_head_1568_; lean_object* v_tail_1569_; lean_object* v___x_1571_; uint8_t v_isShared_1572_; uint8_t v_isSharedCheck_1578_; 
v_head_1568_ = lean_ctor_get(v_a_1565_, 0);
v_tail_1569_ = lean_ctor_get(v_a_1565_, 1);
v_isSharedCheck_1578_ = !lean_is_exclusive(v_a_1565_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1571_ = v_a_1565_;
v_isShared_1572_ = v_isSharedCheck_1578_;
goto v_resetjp_1570_;
}
else
{
lean_inc(v_tail_1569_);
lean_inc(v_head_1568_);
lean_dec(v_a_1565_);
v___x_1571_ = lean_box(0);
v_isShared_1572_ = v_isSharedCheck_1578_;
goto v_resetjp_1570_;
}
v_resetjp_1570_:
{
lean_object* v___x_1573_; lean_object* v___x_1575_; 
v___x_1573_ = l_Lean_mkLevelParam(v_head_1568_);
if (v_isShared_1572_ == 0)
{
lean_ctor_set(v___x_1571_, 1, v_a_1566_);
lean_ctor_set(v___x_1571_, 0, v___x_1573_);
v___x_1575_ = v___x_1571_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1573_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_a_1566_);
v___x_1575_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
v_a_1565_ = v_tail_1569_;
v_a_1566_ = v___x_1575_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22_spec__26(lean_object* v_msgData_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_){
_start:
{
lean_object* v___x_1585_; lean_object* v_env_1586_; uint8_t v___x_1587_; lean_object* v_env_1588_; lean_object* v___x_1589_; lean_object* v_toCold_1590_; lean_object* v_mctx_1591_; lean_object* v_lctx_1592_; lean_object* v_options_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1585_ = lean_st_ref_get(v___y_1583_);
v_env_1586_ = lean_ctor_get(v___x_1585_, 0);
lean_inc_ref(v_env_1586_);
lean_dec(v___x_1585_);
v___x_1587_ = 0;
v_env_1588_ = l_Lean_Environment_setRecordingDeps(v_env_1586_, v___x_1587_);
v___x_1589_ = lean_st_ref_get(v___y_1581_);
v_toCold_1590_ = lean_ctor_get(v___y_1582_, 0);
v_mctx_1591_ = lean_ctor_get(v___x_1589_, 0);
lean_inc_ref(v_mctx_1591_);
lean_dec(v___x_1589_);
v_lctx_1592_ = lean_ctor_get(v___y_1580_, 2);
v_options_1593_ = lean_ctor_get(v_toCold_1590_, 2);
lean_inc_ref(v_options_1593_);
lean_inc_ref(v_lctx_1592_);
v___x_1594_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1594_, 0, v_env_1588_);
lean_ctor_set(v___x_1594_, 1, v_mctx_1591_);
lean_ctor_set(v___x_1594_, 2, v_lctx_1592_);
lean_ctor_set(v___x_1594_, 3, v_options_1593_);
v___x_1595_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1595_, 0, v___x_1594_);
lean_ctor_set(v___x_1595_, 1, v_msgData_1579_);
v___x_1596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22_spec__26___boxed(lean_object* v_msgData_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_){
_start:
{
lean_object* v_res_1603_; 
v_res_1603_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22_spec__26(v_msgData_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_);
lean_dec(v___y_1601_);
lean_dec_ref(v___y_1600_);
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(lean_object* v_msg_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_){
_start:
{
lean_object* v_ref_1610_; lean_object* v___x_1611_; lean_object* v_a_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1620_; 
v_ref_1610_ = lean_ctor_get(v___y_1607_, 2);
v___x_1611_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22_spec__26(v_msg_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_);
v_a_1612_ = lean_ctor_get(v___x_1611_, 0);
v_isSharedCheck_1620_ = !lean_is_exclusive(v___x_1611_);
if (v_isSharedCheck_1620_ == 0)
{
v___x_1614_ = v___x_1611_;
v_isShared_1615_ = v_isSharedCheck_1620_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_a_1612_);
lean_dec(v___x_1611_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1620_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1616_; lean_object* v___x_1618_; 
lean_inc(v_ref_1610_);
v___x_1616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1616_, 0, v_ref_1610_);
lean_ctor_set(v___x_1616_, 1, v_a_1612_);
if (v_isShared_1615_ == 0)
{
lean_ctor_set_tag(v___x_1614_, 1);
lean_ctor_set(v___x_1614_, 0, v___x_1616_);
v___x_1618_ = v___x_1614_;
goto v_reusejp_1617_;
}
else
{
lean_object* v_reuseFailAlloc_1619_; 
v_reuseFailAlloc_1619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1619_, 0, v___x_1616_);
v___x_1618_ = v_reuseFailAlloc_1619_;
goto v_reusejp_1617_;
}
v_reusejp_1617_:
{
return v___x_1618_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg___boxed(lean_object* v_msg_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v_res_1627_; 
v_res_1627_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(v_msg_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_);
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
lean_dec(v___y_1623_);
lean_dec_ref(v___y_1622_);
return v_res_1627_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___redArg(lean_object* v_ref_1628_, lean_object* v_msg_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
lean_object* v_toCold_1635_; lean_object* v_currRecDepth_1636_; lean_object* v_ref_1637_; uint16_t v_optionFlags_1638_; uint8_t v_suppressElabErrors_1639_; uint8_t v_checkDeprecated_1640_; uint8_t v_isRecordingDeps_1641_; lean_object* v_ref_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v_toCold_1635_ = lean_ctor_get(v___y_1632_, 0);
v_currRecDepth_1636_ = lean_ctor_get(v___y_1632_, 1);
v_ref_1637_ = lean_ctor_get(v___y_1632_, 2);
v_optionFlags_1638_ = lean_ctor_get_uint16(v___y_1632_, sizeof(void*)*3);
v_suppressElabErrors_1639_ = lean_ctor_get_uint8(v___y_1632_, sizeof(void*)*3 + 2);
v_checkDeprecated_1640_ = lean_ctor_get_uint8(v___y_1632_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1641_ = lean_ctor_get_uint8(v___y_1632_, sizeof(void*)*3 + 4);
v_ref_1642_ = l_Lean_replaceRef(v_ref_1628_, v_ref_1637_);
lean_inc(v_currRecDepth_1636_);
lean_inc_ref(v_toCold_1635_);
v___x_1643_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1643_, 0, v_toCold_1635_);
lean_ctor_set(v___x_1643_, 1, v_currRecDepth_1636_);
lean_ctor_set(v___x_1643_, 2, v_ref_1642_);
lean_ctor_set_uint16(v___x_1643_, sizeof(void*)*3, v_optionFlags_1638_);
lean_ctor_set_uint8(v___x_1643_, sizeof(void*)*3 + 2, v_suppressElabErrors_1639_);
lean_ctor_set_uint8(v___x_1643_, sizeof(void*)*3 + 3, v_checkDeprecated_1640_);
lean_ctor_set_uint8(v___x_1643_, sizeof(void*)*3 + 4, v_isRecordingDeps_1641_);
v___x_1644_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(v_msg_1629_, v___y_1630_, v___y_1631_, v___x_1643_, v___y_1633_);
lean_dec_ref_known(v___x_1643_, 3);
return v___x_1644_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___redArg___boxed(lean_object* v_ref_1645_, lean_object* v_msg_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_){
_start:
{
lean_object* v_res_1652_; 
v_res_1652_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___redArg(v_ref_1645_, v_msg_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_);
lean_dec(v___y_1650_);
lean_dec_ref(v___y_1649_);
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
lean_dec(v_ref_1645_);
return v_res_1652_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0(void){
_start:
{
lean_object* v___x_1653_; 
v___x_1653_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1653_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1(void){
_start:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; 
v___x_1654_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0);
v___x_1655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1654_);
return v___x_1655_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__2(void){
_start:
{
lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
v___x_1656_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1);
v___x_1657_ = lean_unsigned_to_nat(0u);
v___x_1658_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1657_);
lean_ctor_set(v___x_1658_, 1, v___x_1657_);
lean_ctor_set(v___x_1658_, 2, v___x_1657_);
lean_ctor_set(v___x_1658_, 3, v___x_1657_);
lean_ctor_set(v___x_1658_, 4, v___x_1656_);
lean_ctor_set(v___x_1658_, 5, v___x_1656_);
lean_ctor_set(v___x_1658_, 6, v___x_1656_);
lean_ctor_set(v___x_1658_, 7, v___x_1656_);
lean_ctor_set(v___x_1658_, 8, v___x_1656_);
lean_ctor_set(v___x_1658_, 9, v___x_1656_);
lean_ctor_set(v___x_1658_, 10, v___x_1656_);
return v___x_1658_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__3(void){
_start:
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; 
v___x_1659_ = lean_unsigned_to_nat(32u);
v___x_1660_ = lean_mk_empty_array_with_capacity(v___x_1659_);
v___x_1661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1660_);
return v___x_1661_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__4(void){
_start:
{
size_t v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1662_ = ((size_t)5ULL);
v___x_1663_ = lean_unsigned_to_nat(0u);
v___x_1664_ = lean_unsigned_to_nat(32u);
v___x_1665_ = lean_mk_empty_array_with_capacity(v___x_1664_);
v___x_1666_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__3);
v___x_1667_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1667_, 0, v___x_1666_);
lean_ctor_set(v___x_1667_, 1, v___x_1665_);
lean_ctor_set(v___x_1667_, 2, v___x_1663_);
lean_ctor_set(v___x_1667_, 3, v___x_1663_);
lean_ctor_set_usize(v___x_1667_, 4, v___x_1662_);
return v___x_1667_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__5(void){
_start:
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1668_ = lean_box(1);
v___x_1669_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__4);
v___x_1670_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__1);
v___x_1671_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1670_);
lean_ctor_set(v___x_1671_, 1, v___x_1669_);
lean_ctor_set(v___x_1671_, 2, v___x_1668_);
return v___x_1671_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7(void){
_start:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1673_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__6));
v___x_1674_ = l_Lean_stringToMessageData(v___x_1673_);
return v___x_1674_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__9(void){
_start:
{
lean_object* v___x_1676_; lean_object* v___x_1677_; 
v___x_1676_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__8));
v___x_1677_ = l_Lean_stringToMessageData(v___x_1676_);
return v___x_1677_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__11(void){
_start:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1679_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__10));
v___x_1680_ = l_Lean_stringToMessageData(v___x_1679_);
return v___x_1680_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__13(void){
_start:
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
v___x_1682_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__12));
v___x_1683_ = l_Lean_stringToMessageData(v___x_1682_);
return v___x_1683_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__15(void){
_start:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1685_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__14));
v___x_1686_ = l_Lean_stringToMessageData(v___x_1685_);
return v___x_1686_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__17(void){
_start:
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1688_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__16));
v___x_1689_ = l_Lean_stringToMessageData(v___x_1688_);
return v___x_1689_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__19(void){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1691_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__18));
v___x_1692_ = l_Lean_stringToMessageData(v___x_1691_);
return v___x_1692_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__21(void){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__20));
v___x_1695_ = l_Lean_stringToMessageData(v___x_1694_);
return v___x_1695_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__23(void){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1697_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__22));
v___x_1698_ = l_Lean_stringToMessageData(v___x_1697_);
return v___x_1698_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__25(void){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; 
v___x_1700_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__24));
v___x_1701_ = l_Lean_stringToMessageData(v___x_1700_);
return v___x_1701_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__27(void){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; 
v___x_1703_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__26));
v___x_1704_ = l_Lean_stringToMessageData(v___x_1703_);
return v___x_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg(lean_object* v_msg_1705_, lean_object* v_declHint_1706_, lean_object* v___y_1707_){
_start:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v_env_1711_; uint8_t v___x_1712_; 
v___x_1709_ = lean_box(0);
v___x_1710_ = lean_st_ref_get(v___y_1707_);
v_env_1711_ = lean_ctor_get(v___x_1710_, 0);
lean_inc_ref(v_env_1711_);
lean_dec(v___x_1710_);
v___x_1712_ = l_Lean_Name_isAnonymous(v_declHint_1706_);
if (v___x_1712_ == 0)
{
uint8_t v_isExporting_1713_; 
v_isExporting_1713_ = lean_ctor_get_uint8(v_env_1711_, sizeof(void*)*13);
if (v_isExporting_1713_ == 0)
{
lean_object* v___x_1714_; 
lean_dec_ref(v_env_1711_);
lean_dec(v_declHint_1706_);
v___x_1714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1714_, 0, v_msg_1705_);
return v___x_1714_;
}
else
{
lean_object* v___x_1715_; uint8_t v___x_1716_; 
lean_inc_ref(v_env_1711_);
v___x_1715_ = l_Lean_Environment_setExporting(v_env_1711_, v___x_1712_);
lean_inc(v_declHint_1706_);
lean_inc_ref(v___x_1715_);
v___x_1716_ = l_Lean_Environment_contains(v___x_1715_, v_declHint_1706_, v_isExporting_1713_);
if (v___x_1716_ == 0)
{
lean_object* v___x_1717_; 
lean_dec_ref(v___x_1715_);
lean_dec_ref(v_env_1711_);
lean_dec(v_declHint_1706_);
v___x_1717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1717_, 0, v_msg_1705_);
return v___x_1717_;
}
else
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v_c_1723_; lean_object* v___x_1724_; 
v___x_1718_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__2);
v___x_1719_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__5);
v___x_1720_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1715_);
v___x_1721_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1715_);
lean_ctor_set(v___x_1721_, 1, v___x_1718_);
lean_ctor_set(v___x_1721_, 2, v___x_1719_);
lean_ctor_set(v___x_1721_, 3, v___x_1720_);
lean_inc(v_declHint_1706_);
v___x_1722_ = l_Lean_MessageData_ofConstName(v_declHint_1706_, v___x_1712_);
v_c_1723_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_1723_, 0, v___x_1721_);
lean_ctor_set(v_c_1723_, 1, v___x_1722_);
v___x_1724_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1715_, v_declHint_1706_);
lean_dec_ref(v___x_1715_);
if (lean_obj_tag(v___x_1724_) == 0)
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; 
lean_dec_ref(v_env_1711_);
lean_dec(v_declHint_1706_);
v___x_1725_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7);
v___x_1726_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1725_);
lean_ctor_set(v___x_1726_, 1, v_c_1723_);
v___x_1727_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__9);
v___x_1728_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1728_, 0, v___x_1726_);
lean_ctor_set(v___x_1728_, 1, v___x_1727_);
v___x_1729_ = l_Lean_MessageData_note(v___x_1728_);
v___x_1730_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1730_, 0, v_msg_1705_);
lean_ctor_set(v___x_1730_, 1, v___x_1729_);
v___x_1731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1730_);
return v___x_1731_;
}
else
{
lean_object* v_val_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1785_; 
v_val_1732_ = lean_ctor_get(v___x_1724_, 0);
v_isSharedCheck_1785_ = !lean_is_exclusive(v___x_1724_);
if (v_isSharedCheck_1785_ == 0)
{
v___x_1734_ = v___x_1724_;
v_isShared_1735_ = v_isSharedCheck_1785_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_val_1732_);
lean_dec(v___x_1724_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1785_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v___x_1736_; lean_object* v_modules_1737_; lean_object* v_moduleNames_1738_; lean_object* v_mod_1739_; uint8_t v___x_1754_; 
v___x_1736_ = l_Lean_Environment_header(v_env_1711_);
lean_dec_ref(v_env_1711_);
v_modules_1737_ = lean_ctor_get(v___x_1736_, 3);
lean_inc_ref(v_modules_1737_);
v_moduleNames_1738_ = lean_ctor_get(v___x_1736_, 4);
lean_inc_ref(v_moduleNames_1738_);
lean_dec_ref(v___x_1736_);
v_mod_1739_ = lean_array_get(v___x_1709_, v_moduleNames_1738_, v_val_1732_);
lean_dec_ref(v_moduleNames_1738_);
v___x_1754_ = l_Lean_isPrivateName(v_declHint_1706_);
lean_dec(v_declHint_1706_);
if (v___x_1754_ == 0)
{
lean_object* v___x_1755_; uint8_t v___x_1756_; 
v___x_1755_ = lean_array_get_size(v_modules_1737_);
v___x_1756_ = lean_nat_dec_lt(v_val_1732_, v___x_1755_);
if (v___x_1756_ == 0)
{
lean_dec_ref(v_modules_1737_);
lean_dec(v_val_1732_);
goto v___jp_1740_;
}
else
{
lean_object* v___x_1757_; lean_object* v_toImport_1758_; uint8_t v_isExported_1759_; 
v___x_1757_ = lean_array_fget(v_modules_1737_, v_val_1732_);
lean_dec(v_val_1732_);
lean_dec_ref(v_modules_1737_);
v_toImport_1758_ = lean_ctor_get(v___x_1757_, 0);
lean_inc_ref(v_toImport_1758_);
lean_dec(v___x_1757_);
v_isExported_1759_ = lean_ctor_get_uint8(v_toImport_1758_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1758_);
if (v_isExported_1759_ == 0)
{
goto v___jp_1740_;
}
else
{
lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
lean_del_object(v___x_1734_);
v___x_1760_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__17);
v___x_1761_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1760_);
lean_ctor_set(v___x_1761_, 1, v_c_1723_);
v___x_1762_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__19);
v___x_1763_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1761_);
lean_ctor_set(v___x_1763_, 1, v___x_1762_);
v___x_1764_ = l_Lean_MessageData_ofName(v_mod_1739_);
lean_inc_ref(v___x_1764_);
v___x_1765_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1763_);
lean_ctor_set(v___x_1765_, 1, v___x_1764_);
v___x_1766_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__21);
v___x_1767_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1765_);
lean_ctor_set(v___x_1767_, 1, v___x_1766_);
v___x_1768_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1767_);
lean_ctor_set(v___x_1768_, 1, v___x_1764_);
v___x_1769_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__23);
v___x_1770_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1768_);
lean_ctor_set(v___x_1770_, 1, v___x_1769_);
v___x_1771_ = l_Lean_MessageData_note(v___x_1770_);
v___x_1772_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1772_, 0, v_msg_1705_);
lean_ctor_set(v___x_1772_, 1, v___x_1771_);
v___x_1773_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1772_);
return v___x_1773_;
}
}
}
else
{
lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
lean_dec_ref(v_modules_1737_);
lean_del_object(v___x_1734_);
lean_dec(v_val_1732_);
v___x_1774_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__7);
v___x_1775_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1774_);
lean_ctor_set(v___x_1775_, 1, v_c_1723_);
v___x_1776_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__25);
v___x_1777_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1775_);
lean_ctor_set(v___x_1777_, 1, v___x_1776_);
v___x_1778_ = l_Lean_MessageData_ofName(v_mod_1739_);
v___x_1779_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1779_, 0, v___x_1777_);
lean_ctor_set(v___x_1779_, 1, v___x_1778_);
v___x_1780_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__27);
v___x_1781_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1781_, 0, v___x_1779_);
lean_ctor_set(v___x_1781_, 1, v___x_1780_);
v___x_1782_ = l_Lean_MessageData_note(v___x_1781_);
v___x_1783_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1783_, 0, v_msg_1705_);
lean_ctor_set(v___x_1783_, 1, v___x_1782_);
v___x_1784_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1783_);
return v___x_1784_;
}
v___jp_1740_:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1752_; 
v___x_1741_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__11);
v___x_1742_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1741_);
lean_ctor_set(v___x_1742_, 1, v_c_1723_);
v___x_1743_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__13);
v___x_1744_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1742_);
lean_ctor_set(v___x_1744_, 1, v___x_1743_);
v___x_1745_ = l_Lean_MessageData_ofName(v_mod_1739_);
v___x_1746_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1746_, 0, v___x_1744_);
lean_ctor_set(v___x_1746_, 1, v___x_1745_);
v___x_1747_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__15);
v___x_1748_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1746_);
lean_ctor_set(v___x_1748_, 1, v___x_1747_);
v___x_1749_ = l_Lean_MessageData_note(v___x_1748_);
v___x_1750_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1750_, 0, v_msg_1705_);
lean_ctor_set(v___x_1750_, 1, v___x_1749_);
if (v_isShared_1735_ == 0)
{
lean_ctor_set_tag(v___x_1734_, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1750_);
v___x_1752_ = v___x_1734_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v___x_1750_);
v___x_1752_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
return v___x_1752_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1786_; 
lean_dec_ref(v_env_1711_);
lean_dec(v_declHint_1706_);
v___x_1786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1786_, 0, v_msg_1705_);
return v___x_1786_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___boxed(lean_object* v_msg_1787_, lean_object* v_declHint_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_){
_start:
{
lean_object* v_res_1791_; 
v_res_1791_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg(v_msg_1787_, v_declHint_1788_, v___y_1789_);
lean_dec(v___y_1789_);
return v_res_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24(lean_object* v_msg_1792_, lean_object* v_declHint_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v___x_1799_; lean_object* v_a_1800_; lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1809_; 
v___x_1799_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg(v_msg_1792_, v_declHint_1793_, v___y_1797_);
v_a_1800_ = lean_ctor_get(v___x_1799_, 0);
v_isSharedCheck_1809_ = !lean_is_exclusive(v___x_1799_);
if (v_isSharedCheck_1809_ == 0)
{
v___x_1802_ = v___x_1799_;
v_isShared_1803_ = v_isSharedCheck_1809_;
goto v_resetjp_1801_;
}
else
{
lean_inc(v_a_1800_);
lean_dec(v___x_1799_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1809_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1807_; 
v___x_1804_ = l_Lean_unknownIdentifierMessageTag;
v___x_1805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1804_);
lean_ctor_set(v___x_1805_, 1, v_a_1800_);
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 0, v___x_1805_);
v___x_1807_ = v___x_1802_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1808_; 
v_reuseFailAlloc_1808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1808_, 0, v___x_1805_);
v___x_1807_ = v_reuseFailAlloc_1808_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
return v___x_1807_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24___boxed(lean_object* v_msg_1810_, lean_object* v_declHint_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_res_1817_; 
v_res_1817_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24(v_msg_1810_, v_declHint_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___redArg(lean_object* v_ref_1818_, lean_object* v_msg_1819_, lean_object* v_declHint_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_){
_start:
{
lean_object* v___x_1826_; lean_object* v_a_1827_; lean_object* v___x_1828_; 
v___x_1826_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24(v_msg_1819_, v_declHint_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
v_a_1827_ = lean_ctor_get(v___x_1826_, 0);
lean_inc(v_a_1827_);
lean_dec_ref(v___x_1826_);
v___x_1828_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___redArg(v_ref_1818_, v_a_1827_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___redArg___boxed(lean_object* v_ref_1829_, lean_object* v_msg_1830_, lean_object* v_declHint_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_){
_start:
{
lean_object* v_res_1837_; 
v_res_1837_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___redArg(v_ref_1829_, v_msg_1830_, v_declHint_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_);
lean_dec(v___y_1835_);
lean_dec_ref(v___y_1834_);
lean_dec(v___y_1833_);
lean_dec_ref(v___y_1832_);
lean_dec(v_ref_1829_);
return v_res_1837_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_1839_; lean_object* v___x_1840_; 
v___x_1839_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__0));
v___x_1840_ = l_Lean_stringToMessageData(v___x_1839_);
return v___x_1840_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1842_; lean_object* v___x_1843_; 
v___x_1842_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__2));
v___x_1843_ = l_Lean_stringToMessageData(v___x_1842_);
return v___x_1843_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg(lean_object* v_ref_1844_, lean_object* v_constName_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_){
_start:
{
lean_object* v___x_1851_; uint8_t v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1851_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__1);
v___x_1852_ = 0;
lean_inc(v_constName_1845_);
v___x_1853_ = l_Lean_MessageData_ofConstName(v_constName_1845_, v___x_1852_);
v___x_1854_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1851_);
lean_ctor_set(v___x_1854_, 1, v___x_1853_);
v___x_1855_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3);
v___x_1856_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1854_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
v___x_1857_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___redArg(v_ref_1844_, v___x_1856_, v_constName_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_);
return v___x_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___boxed(lean_object* v_ref_1858_, lean_object* v_constName_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_){
_start:
{
lean_object* v_res_1865_; 
v_res_1865_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg(v_ref_1858_, v_constName_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_);
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
lean_dec(v_ref_1858_);
return v_res_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(lean_object* v_constName_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_){
_start:
{
lean_object* v_ref_1872_; lean_object* v___x_1873_; 
v_ref_1872_ = lean_ctor_get(v___y_1869_, 2);
v___x_1873_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg(v_ref_1872_, v_constName_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1874_, v___y_1875_, v___y_1876_, v___y_1877_, v___y_1878_);
lean_dec(v___y_1878_);
lean_dec_ref(v___y_1877_);
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(lean_object* v_constName_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_){
_start:
{
lean_object* v___x_1887_; lean_object* v_env_1888_; uint8_t v___x_1889_; lean_object* v___x_1890_; 
v___x_1887_ = lean_st_ref_get(v___y_1885_);
v_env_1888_ = lean_ctor_get(v___x_1887_, 0);
lean_inc_ref(v_env_1888_);
lean_dec(v___x_1887_);
v___x_1889_ = 0;
lean_inc(v_constName_1881_);
v___x_1890_ = l_Lean_Environment_findConstVal_x3f(v_env_1888_, v_constName_1881_, v___x_1889_);
if (lean_obj_tag(v___x_1890_) == 0)
{
lean_object* v___x_1891_; 
v___x_1891_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_);
return v___x_1891_;
}
else
{
lean_object* v_val_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1899_; 
lean_dec(v_constName_1881_);
v_val_1892_ = lean_ctor_get(v___x_1890_, 0);
v_isSharedCheck_1899_ = !lean_is_exclusive(v___x_1890_);
if (v_isSharedCheck_1899_ == 0)
{
v___x_1894_ = v___x_1890_;
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_val_1892_);
lean_dec(v___x_1890_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1897_; 
if (v_isShared_1895_ == 0)
{
lean_ctor_set_tag(v___x_1894_, 0);
v___x_1897_ = v___x_1894_;
goto v_reusejp_1896_;
}
else
{
lean_object* v_reuseFailAlloc_1898_; 
v_reuseFailAlloc_1898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1898_, 0, v_val_1892_);
v___x_1897_ = v_reuseFailAlloc_1898_;
goto v_reusejp_1896_;
}
v_reusejp_1896_:
{
return v___x_1897_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1___boxed(lean_object* v_constName_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_){
_start:
{
lean_object* v_res_1906_; 
v_res_1906_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v_constName_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
lean_dec(v___y_1904_);
lean_dec_ref(v___y_1903_);
lean_dec(v___y_1902_);
lean_dec_ref(v___y_1901_);
return v_res_1906_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg___closed__0(void){
_start:
{
lean_object* v___x_1907_; lean_object* v___x_1908_; 
v___x_1907_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0);
v___x_1908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1908_, 0, v___x_1907_);
return v___x_1908_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg(){
_start:
{
lean_object* v___x_1910_; 
v___x_1910_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg___closed__0);
return v___x_1910_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg___boxed(lean_object* v___dummy_1911_){
_start:
{
lean_object* v_res_1912_; 
v_res_1912_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg();
return v_res_1912_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0(void){
_start:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; 
v___x_1913_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg___closed__0);
v___x_1914_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1913_);
return v___x_1914_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1(void){
_start:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0);
v___x_1916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1915_);
lean_ctor_set(v___x_1916_, 1, v___x_1915_);
return v___x_1916_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2(void){
_start:
{
lean_object* v___x_1917_; 
v___x_1917_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16___redArg();
return v___x_1917_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__3(void){
_start:
{
lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1918_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0);
v___x_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1919_, 0, v___x_1918_);
lean_ctor_set(v___x_1919_, 1, v___x_1918_);
return v___x_1919_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__4(void){
_start:
{
lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1920_ = lean_unsigned_to_nat(0u);
v___x_1921_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0);
v___x_1922_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1921_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
lean_ctor_set(v___x_1922_, 2, v___x_1920_);
return v___x_1922_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5(void){
_start:
{
lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1923_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__4);
v___x_1924_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__3);
v___x_1925_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__0);
v___x_1926_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2);
v___x_1927_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1926_);
lean_ctor_set(v___x_1927_, 1, v___x_1925_);
lean_ctor_set(v___x_1927_, 2, v___x_1924_);
lean_ctor_set(v___x_1927_, 3, v___x_1925_);
lean_ctor_set(v___x_1927_, 4, v___x_1925_);
lean_ctor_set(v___x_1927_, 5, v___x_1925_);
lean_ctor_set(v___x_1927_, 6, v___x_1923_);
return v___x_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(lean_object* v_declName_1928_, uint8_t v_s_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_){
_start:
{
lean_object* v___x_1933_; lean_object* v_env_1934_; lean_object* v_nextMacroScope_1935_; lean_object* v_ngen_1936_; lean_object* v_auxDeclNGen_1937_; lean_object* v_traceState_1938_; lean_object* v_recordedDeps_1939_; lean_object* v_messages_1940_; lean_object* v_infoState_1941_; lean_object* v_snapshotTasks_1942_; lean_object* v___x_1944_; uint8_t v_isShared_1945_; uint8_t v_isSharedCheck_1971_; 
v___x_1933_ = lean_st_ref_take(v___y_1931_);
v_env_1934_ = lean_ctor_get(v___x_1933_, 0);
v_nextMacroScope_1935_ = lean_ctor_get(v___x_1933_, 1);
v_ngen_1936_ = lean_ctor_get(v___x_1933_, 2);
v_auxDeclNGen_1937_ = lean_ctor_get(v___x_1933_, 3);
v_traceState_1938_ = lean_ctor_get(v___x_1933_, 4);
v_recordedDeps_1939_ = lean_ctor_get(v___x_1933_, 6);
v_messages_1940_ = lean_ctor_get(v___x_1933_, 7);
v_infoState_1941_ = lean_ctor_get(v___x_1933_, 8);
v_snapshotTasks_1942_ = lean_ctor_get(v___x_1933_, 9);
v_isSharedCheck_1971_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1971_ == 0)
{
lean_object* v_unused_1972_; 
v_unused_1972_ = lean_ctor_get(v___x_1933_, 5);
lean_dec(v_unused_1972_);
v___x_1944_ = v___x_1933_;
v_isShared_1945_ = v_isSharedCheck_1971_;
goto v_resetjp_1943_;
}
else
{
lean_inc(v_snapshotTasks_1942_);
lean_inc(v_infoState_1941_);
lean_inc(v_messages_1940_);
lean_inc(v_recordedDeps_1939_);
lean_inc(v_traceState_1938_);
lean_inc(v_auxDeclNGen_1937_);
lean_inc(v_ngen_1936_);
lean_inc(v_nextMacroScope_1935_);
lean_inc(v_env_1934_);
lean_dec(v___x_1933_);
v___x_1944_ = lean_box(0);
v_isShared_1945_ = v_isSharedCheck_1971_;
goto v_resetjp_1943_;
}
v_resetjp_1943_:
{
uint8_t v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1951_; 
v___x_1946_ = 0;
v___x_1947_ = lean_box(0);
v___x_1948_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_1934_, v_declName_1928_, v_s_1929_, v___x_1946_, v___x_1947_);
v___x_1949_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1);
if (v_isShared_1945_ == 0)
{
lean_ctor_set(v___x_1944_, 5, v___x_1949_);
lean_ctor_set(v___x_1944_, 0, v___x_1948_);
v___x_1951_ = v___x_1944_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___x_1948_);
lean_ctor_set(v_reuseFailAlloc_1970_, 1, v_nextMacroScope_1935_);
lean_ctor_set(v_reuseFailAlloc_1970_, 2, v_ngen_1936_);
lean_ctor_set(v_reuseFailAlloc_1970_, 3, v_auxDeclNGen_1937_);
lean_ctor_set(v_reuseFailAlloc_1970_, 4, v_traceState_1938_);
lean_ctor_set(v_reuseFailAlloc_1970_, 5, v___x_1949_);
lean_ctor_set(v_reuseFailAlloc_1970_, 6, v_recordedDeps_1939_);
lean_ctor_set(v_reuseFailAlloc_1970_, 7, v_messages_1940_);
lean_ctor_set(v_reuseFailAlloc_1970_, 8, v_infoState_1941_);
lean_ctor_set(v_reuseFailAlloc_1970_, 9, v_snapshotTasks_1942_);
v___x_1951_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v_mctx_1954_; lean_object* v_zetaDeltaFVarIds_1955_; lean_object* v_postponed_1956_; lean_object* v_diag_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_1968_; 
v___x_1952_ = lean_st_ref_put(v___y_1931_, v___x_1951_);
v___x_1953_ = lean_st_ref_take(v___y_1930_);
v_mctx_1954_ = lean_ctor_get(v___x_1953_, 0);
v_zetaDeltaFVarIds_1955_ = lean_ctor_get(v___x_1953_, 2);
v_postponed_1956_ = lean_ctor_get(v___x_1953_, 3);
v_diag_1957_ = lean_ctor_get(v___x_1953_, 4);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1953_);
if (v_isSharedCheck_1968_ == 0)
{
lean_object* v_unused_1969_; 
v_unused_1969_ = lean_ctor_get(v___x_1953_, 1);
lean_dec(v_unused_1969_);
v___x_1959_ = v___x_1953_;
v_isShared_1960_ = v_isSharedCheck_1968_;
goto v_resetjp_1958_;
}
else
{
lean_inc(v_diag_1957_);
lean_inc(v_postponed_1956_);
lean_inc(v_zetaDeltaFVarIds_1955_);
lean_inc(v_mctx_1954_);
lean_dec(v___x_1953_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_1968_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1964_; 
v___x_1961_ = lean_box(0);
v___x_1962_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5);
if (v_isShared_1960_ == 0)
{
lean_ctor_set(v___x_1959_, 1, v___x_1962_);
v___x_1964_ = v___x_1959_;
goto v_reusejp_1963_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v_mctx_1954_);
lean_ctor_set(v_reuseFailAlloc_1967_, 1, v___x_1962_);
lean_ctor_set(v_reuseFailAlloc_1967_, 2, v_zetaDeltaFVarIds_1955_);
lean_ctor_set(v_reuseFailAlloc_1967_, 3, v_postponed_1956_);
lean_ctor_set(v_reuseFailAlloc_1967_, 4, v_diag_1957_);
v___x_1964_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1963_;
}
v_reusejp_1963_:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; 
v___x_1965_ = lean_st_ref_put(v___y_1930_, v___x_1964_);
v___x_1966_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1961_);
return v___x_1966_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___boxed(lean_object* v_declName_1973_, lean_object* v_s_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_){
_start:
{
uint8_t v_s_boxed_1978_; lean_object* v_res_1979_; 
v_s_boxed_1978_ = lean_unbox(v_s_1974_);
v_res_1979_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_1973_, v_s_boxed_1978_, v___y_1975_, v___y_1976_);
lean_dec(v___y_1976_);
lean_dec(v___y_1975_);
return v_res_1979_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(lean_object* v_declName_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_){
_start:
{
uint8_t v___x_1986_; lean_object* v___x_1987_; 
v___x_1986_ = 0;
v___x_1987_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_1980_, v___x_1986_, v___y_1982_, v___y_1984_);
return v___x_1987_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15___boxed(lean_object* v_declName_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_){
_start:
{
lean_object* v_res_1994_; 
v_res_1994_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(v_declName_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_);
lean_dec(v___y_1992_);
lean_dec_ref(v___y_1991_);
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
return v_res_1994_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(lean_object* v_constName_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_){
_start:
{
lean_object* v___x_2001_; lean_object* v_env_2002_; uint8_t v___x_2003_; lean_object* v___x_2004_; 
v___x_2001_ = lean_st_ref_get(v___y_1999_);
v_env_2002_ = lean_ctor_get(v___x_2001_, 0);
lean_inc_ref(v_env_2002_);
lean_dec(v___x_2001_);
v___x_2003_ = 0;
lean_inc(v_constName_1995_);
v___x_2004_ = l_Lean_Environment_find_x3f(v_env_2002_, v_constName_1995_, v___x_2003_);
if (lean_obj_tag(v___x_2004_) == 0)
{
lean_object* v___x_2005_; 
v___x_2005_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
return v___x_2005_;
}
else
{
lean_object* v_val_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2013_; 
lean_dec(v_constName_1995_);
v_val_2006_ = lean_ctor_get(v___x_2004_, 0);
v_isSharedCheck_2013_ = !lean_is_exclusive(v___x_2004_);
if (v_isSharedCheck_2013_ == 0)
{
v___x_2008_ = v___x_2004_;
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_val_2006_);
lean_dec(v___x_2004_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2011_; 
if (v_isShared_2009_ == 0)
{
lean_ctor_set_tag(v___x_2008_, 0);
v___x_2011_ = v___x_2008_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_val_2006_);
v___x_2011_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
return v___x_2011_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0___boxed(lean_object* v_constName_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
lean_object* v_res_2020_; 
v_res_2020_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_constName_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_);
lean_dec(v___y_2018_);
lean_dec_ref(v___y_2017_);
lean_dec(v___y_2016_);
lean_dec_ref(v___y_2015_);
return v_res_2020_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1(void){
_start:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; 
v___x_2022_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__0));
v___x_2023_ = l_Lean_stringToMessageData(v___x_2022_);
return v___x_2023_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3(void){
_start:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; 
v___x_2025_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__2));
v___x_2026_ = l_Lean_stringToMessageData(v___x_2025_);
return v___x_2026_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5(void){
_start:
{
lean_object* v___x_2028_; lean_object* v___x_2029_; 
v___x_2028_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__4));
v___x_2029_ = l_Lean_stringToMessageData(v___x_2028_);
return v___x_2029_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7(void){
_start:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2031_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__6));
v___x_2032_ = l_Lean_stringToMessageData(v___x_2031_);
return v___x_2032_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(lean_object* v_attrName_2033_, lean_object* v_declName_2034_, lean_object* v_asyncPrefix_x3f_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
lean_object* v___y_2042_; 
if (lean_obj_tag(v_asyncPrefix_x3f_2035_) == 0)
{
lean_object* v___x_2055_; 
v___x_2055_ = l_Lean_MessageData_nil;
v___y_2042_ = v___x_2055_;
goto v___jp_2041_;
}
else
{
lean_object* v_val_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
v_val_2056_ = lean_ctor_get(v_asyncPrefix_x3f_2035_, 0);
lean_inc(v_val_2056_);
lean_dec_ref_known(v_asyncPrefix_x3f_2035_, 1);
v___x_2057_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__7);
v___x_2058_ = l_Lean_MessageData_ofName(v_val_2056_);
v___x_2059_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2057_);
lean_ctor_set(v___x_2059_, 1, v___x_2058_);
v___x_2060_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg___closed__3);
v___x_2061_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2059_);
lean_ctor_set(v___x_2061_, 1, v___x_2060_);
v___y_2042_ = v___x_2061_;
goto v___jp_2041_;
}
v___jp_2041_:
{
lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; uint8_t v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
v___x_2043_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1);
v___x_2044_ = l_Lean_MessageData_ofName(v_attrName_2033_);
v___x_2045_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2045_, 0, v___x_2043_);
lean_ctor_set(v___x_2045_, 1, v___x_2044_);
v___x_2046_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3);
v___x_2047_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2047_, 0, v___x_2045_);
lean_ctor_set(v___x_2047_, 1, v___x_2046_);
v___x_2048_ = 0;
v___x_2049_ = l_Lean_MessageData_ofConstName(v_declName_2034_, v___x_2048_);
v___x_2050_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2050_, 0, v___x_2047_);
lean_ctor_set(v___x_2050_, 1, v___x_2049_);
v___x_2051_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__5);
v___x_2052_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2050_);
lean_ctor_set(v___x_2052_, 1, v___x_2051_);
v___x_2053_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2052_);
lean_ctor_set(v___x_2053_, 1, v___y_2042_);
v___x_2054_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(v___x_2053_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_);
return v___x_2054_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___boxed(lean_object* v_attrName_2062_, lean_object* v_declName_2063_, lean_object* v_asyncPrefix_x3f_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_){
_start:
{
lean_object* v_res_2070_; 
v_res_2070_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_attrName_2062_, v_declName_2063_, v_asyncPrefix_x3f_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_);
lean_dec(v___y_2068_);
lean_dec_ref(v___y_2067_);
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
return v_res_2070_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0(lean_object* v_addEntryFn_2071_, lean_object* v_decl_2072_, lean_object* v_s_2073_){
_start:
{
lean_object* v_importedEntries_2074_; lean_object* v_state_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2083_; 
v_importedEntries_2074_ = lean_ctor_get(v_s_2073_, 0);
v_state_2075_ = lean_ctor_get(v_s_2073_, 1);
v_isSharedCheck_2083_ = !lean_is_exclusive(v_s_2073_);
if (v_isSharedCheck_2083_ == 0)
{
v___x_2077_ = v_s_2073_;
v_isShared_2078_ = v_isSharedCheck_2083_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_state_2075_);
lean_inc(v_importedEntries_2074_);
lean_dec(v_s_2073_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2083_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
lean_object* v_state_2079_; lean_object* v___x_2081_; 
v_state_2079_ = lean_apply_2(v_addEntryFn_2071_, v_state_2075_, v_decl_2072_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 1, v_state_2079_);
v___x_2081_ = v___x_2077_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_importedEntries_2074_);
lean_ctor_set(v_reuseFailAlloc_2082_, 1, v_state_2079_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
return v___x_2081_;
}
}
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1(void){
_start:
{
lean_object* v___x_2085_; lean_object* v___x_2086_; 
v___x_2085_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__0));
v___x_2086_ = l_Lean_stringToMessageData(v___x_2085_);
return v___x_2086_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(lean_object* v_attrName_2087_, lean_object* v_declName_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; uint8_t v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; 
v___x_2094_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__1);
v___x_2095_ = l_Lean_MessageData_ofName(v_attrName_2087_);
v___x_2096_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2096_, 0, v___x_2094_);
lean_ctor_set(v___x_2096_, 1, v___x_2095_);
v___x_2097_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg___closed__3);
v___x_2098_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2098_, 0, v___x_2096_);
lean_ctor_set(v___x_2098_, 1, v___x_2097_);
v___x_2099_ = 0;
v___x_2100_ = l_Lean_MessageData_ofConstName(v_declName_2088_, v___x_2099_);
v___x_2101_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2101_, 0, v___x_2098_);
lean_ctor_set(v___x_2101_, 1, v___x_2100_);
v___x_2102_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___closed__1);
v___x_2103_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2103_, 0, v___x_2101_);
lean_ctor_set(v___x_2103_, 1, v___x_2102_);
v___x_2104_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(v___x_2103_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
return v___x_2104_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg___boxed(lean_object* v_attrName_2105_, lean_object* v_declName_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_, lean_object* v___y_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_attrName_2105_, v_declName_2106_, v___y_2107_, v___y_2108_, v___y_2109_, v___y_2110_);
lean_dec(v___y_2110_);
lean_dec_ref(v___y_2109_);
lean_dec(v___y_2108_);
lean_dec_ref(v___y_2107_);
return v_res_2112_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(lean_object* v_attr_2113_, lean_object* v_decl_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_){
_start:
{
lean_object* v___y_2121_; lean_object* v___y_2122_; lean_object* v___y_2123_; lean_object* v___y_2124_; lean_object* v___y_2125_; lean_object* v___y_2126_; lean_object* v___y_2127_; lean_object* v___y_2128_; lean_object* v___y_2129_; lean_object* v___y_2130_; lean_object* v___y_2131_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___x_2175_; lean_object* v_env_2176_; lean_object* v___y_2178_; lean_object* v___y_2179_; lean_object* v___y_2180_; lean_object* v___y_2181_; lean_object* v___x_2191_; 
v___x_2175_ = lean_st_ref_get(v___y_2118_);
v_env_2176_ = lean_ctor_get(v___x_2175_, 0);
lean_inc_ref(v_env_2176_);
lean_dec(v___x_2175_);
v___x_2191_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2176_, v_decl_2114_);
if (lean_obj_tag(v___x_2191_) == 0)
{
v___y_2178_ = v___y_2115_;
v___y_2179_ = v___y_2116_;
v___y_2180_ = v___y_2117_;
v___y_2181_ = v___y_2118_;
goto v___jp_2177_;
}
else
{
lean_object* v_attr_2192_; lean_object* v_toAttributeImplCore_2193_; lean_object* v_name_2194_; lean_object* v___x_2195_; 
lean_dec_ref_known(v___x_2191_, 1);
lean_dec_ref(v_env_2176_);
v_attr_2192_ = lean_ctor_get(v_attr_2113_, 0);
lean_inc_ref(v_attr_2192_);
lean_dec_ref(v_attr_2113_);
v_toAttributeImplCore_2193_ = lean_ctor_get(v_attr_2192_, 0);
lean_inc_ref(v_toAttributeImplCore_2193_);
lean_dec_ref(v_attr_2192_);
v_name_2194_ = lean_ctor_get(v_toAttributeImplCore_2193_, 1);
lean_inc(v_name_2194_);
lean_dec_ref(v_toAttributeImplCore_2193_);
v___x_2195_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_name_2194_, v_decl_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_);
return v___x_2195_;
}
v___jp_2120_:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v_mctx_2136_; lean_object* v_zetaDeltaFVarIds_2137_; lean_object* v_postponed_2138_; lean_object* v_diag_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2150_; 
v___x_2132_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1);
v___x_2133_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2133_, 0, v___y_2131_);
lean_ctor_set(v___x_2133_, 1, v___y_2122_);
lean_ctor_set(v___x_2133_, 2, v___y_2125_);
lean_ctor_set(v___x_2133_, 3, v___y_2127_);
lean_ctor_set(v___x_2133_, 4, v___y_2124_);
lean_ctor_set(v___x_2133_, 5, v___x_2132_);
lean_ctor_set(v___x_2133_, 6, v___y_2121_);
lean_ctor_set(v___x_2133_, 7, v___y_2130_);
lean_ctor_set(v___x_2133_, 8, v___y_2126_);
lean_ctor_set(v___x_2133_, 9, v___y_2128_);
v___x_2134_ = lean_st_ref_put(v___y_2129_, v___x_2133_);
v___x_2135_ = lean_st_ref_take(v___y_2123_);
v_mctx_2136_ = lean_ctor_get(v___x_2135_, 0);
v_zetaDeltaFVarIds_2137_ = lean_ctor_get(v___x_2135_, 2);
v_postponed_2138_ = lean_ctor_get(v___x_2135_, 3);
v_diag_2139_ = lean_ctor_get(v___x_2135_, 4);
v_isSharedCheck_2150_ = !lean_is_exclusive(v___x_2135_);
if (v_isSharedCheck_2150_ == 0)
{
lean_object* v_unused_2151_; 
v_unused_2151_ = lean_ctor_get(v___x_2135_, 1);
lean_dec(v_unused_2151_);
v___x_2141_ = v___x_2135_;
v_isShared_2142_ = v_isSharedCheck_2150_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_diag_2139_);
lean_inc(v_postponed_2138_);
lean_inc(v_zetaDeltaFVarIds_2137_);
lean_inc(v_mctx_2136_);
lean_dec(v___x_2135_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2150_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2146_; 
v___x_2143_ = lean_box(0);
v___x_2144_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 1, v___x_2144_);
v___x_2146_ = v___x_2141_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v_mctx_2136_);
lean_ctor_set(v_reuseFailAlloc_2149_, 1, v___x_2144_);
lean_ctor_set(v_reuseFailAlloc_2149_, 2, v_zetaDeltaFVarIds_2137_);
lean_ctor_set(v_reuseFailAlloc_2149_, 3, v_postponed_2138_);
lean_ctor_set(v_reuseFailAlloc_2149_, 4, v_diag_2139_);
v___x_2146_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
lean_object* v___x_2147_; lean_object* v___x_2148_; 
v___x_2147_ = lean_st_ref_put(v___y_2123_, v___x_2146_);
v___x_2148_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2143_);
return v___x_2148_;
}
}
}
v___jp_2152_:
{
lean_object* v___x_2155_; lean_object* v_ext_2156_; lean_object* v_toEnvExtension_2157_; lean_object* v_env_2158_; lean_object* v_nextMacroScope_2159_; lean_object* v_ngen_2160_; lean_object* v_auxDeclNGen_2161_; lean_object* v_traceState_2162_; lean_object* v_recordedDeps_2163_; lean_object* v_messages_2164_; lean_object* v_infoState_2165_; lean_object* v_snapshotTasks_2166_; lean_object* v_addEntryFn_2167_; lean_object* v_asyncMode_2168_; uint8_t v_logWrites_2169_; lean_object* v___f_2170_; uint8_t v___x_2171_; 
v___x_2155_ = lean_st_ref_take(v___y_2154_);
v_ext_2156_ = lean_ctor_get(v_attr_2113_, 1);
lean_inc_ref(v_ext_2156_);
lean_dec_ref(v_attr_2113_);
v_toEnvExtension_2157_ = lean_ctor_get(v_ext_2156_, 0);
lean_inc_ref(v_toEnvExtension_2157_);
v_env_2158_ = lean_ctor_get(v___x_2155_, 0);
lean_inc_ref(v_env_2158_);
v_nextMacroScope_2159_ = lean_ctor_get(v___x_2155_, 1);
lean_inc(v_nextMacroScope_2159_);
v_ngen_2160_ = lean_ctor_get(v___x_2155_, 2);
lean_inc_ref(v_ngen_2160_);
v_auxDeclNGen_2161_ = lean_ctor_get(v___x_2155_, 3);
lean_inc_ref(v_auxDeclNGen_2161_);
v_traceState_2162_ = lean_ctor_get(v___x_2155_, 4);
lean_inc_ref(v_traceState_2162_);
v_recordedDeps_2163_ = lean_ctor_get(v___x_2155_, 6);
lean_inc_ref(v_recordedDeps_2163_);
v_messages_2164_ = lean_ctor_get(v___x_2155_, 7);
lean_inc_ref(v_messages_2164_);
v_infoState_2165_ = lean_ctor_get(v___x_2155_, 8);
lean_inc_ref(v_infoState_2165_);
v_snapshotTasks_2166_ = lean_ctor_get(v___x_2155_, 9);
lean_inc_ref(v_snapshotTasks_2166_);
lean_dec(v___x_2155_);
v_addEntryFn_2167_ = lean_ctor_get(v_ext_2156_, 3);
lean_inc(v_addEntryFn_2167_);
lean_dec_ref(v_ext_2156_);
v_asyncMode_2168_ = lean_ctor_get(v_toEnvExtension_2157_, 2);
lean_inc(v_asyncMode_2168_);
v_logWrites_2169_ = lean_ctor_get_uint8(v_toEnvExtension_2157_, sizeof(void*)*6);
lean_inc(v_decl_2114_);
v___f_2170_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___lam__0), 3, 2);
lean_closure_set(v___f_2170_, 0, v_addEntryFn_2167_);
lean_closure_set(v___f_2170_, 1, v_decl_2114_);
v___x_2171_ = 1;
if (v_logWrites_2169_ == 0)
{
lean_object* v___x_2172_; 
v___x_2172_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2157_, v_env_2158_, v___f_2170_, v_asyncMode_2168_, v_decl_2114_, v___x_2171_);
lean_dec(v_asyncMode_2168_);
v___y_2121_ = v_recordedDeps_2163_;
v___y_2122_ = v_nextMacroScope_2159_;
v___y_2123_ = v___y_2153_;
v___y_2124_ = v_traceState_2162_;
v___y_2125_ = v_ngen_2160_;
v___y_2126_ = v_infoState_2165_;
v___y_2127_ = v_auxDeclNGen_2161_;
v___y_2128_ = v_snapshotTasks_2166_;
v___y_2129_ = v___y_2154_;
v___y_2130_ = v_messages_2164_;
v___y_2131_ = v___x_2172_;
goto v___jp_2120_;
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
lean_inc_ref(v_toEnvExtension_2157_);
v___x_2173_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2157_, v_env_2158_);
lean_dec_ref(v_env_2158_);
v___x_2174_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2157_, v___x_2173_, v___f_2170_, v_asyncMode_2168_, v_decl_2114_, v___x_2171_);
lean_dec(v_asyncMode_2168_);
v___y_2121_ = v_recordedDeps_2163_;
v___y_2122_ = v_nextMacroScope_2159_;
v___y_2123_ = v___y_2153_;
v___y_2124_ = v_traceState_2162_;
v___y_2125_ = v_ngen_2160_;
v___y_2126_ = v_infoState_2165_;
v___y_2127_ = v_auxDeclNGen_2161_;
v___y_2128_ = v_snapshotTasks_2166_;
v___y_2129_ = v___y_2154_;
v___y_2130_ = v_messages_2164_;
v___y_2131_ = v___x_2174_;
goto v___jp_2120_;
}
}
v___jp_2177_:
{
lean_object* v_ext_2182_; lean_object* v_toEnvExtension_2183_; lean_object* v_attr_2184_; lean_object* v_asyncMode_2185_; uint8_t v___x_2186_; 
v_ext_2182_ = lean_ctor_get(v_attr_2113_, 1);
v_toEnvExtension_2183_ = lean_ctor_get(v_ext_2182_, 0);
v_attr_2184_ = lean_ctor_get(v_attr_2113_, 0);
v_asyncMode_2185_ = lean_ctor_get(v_toEnvExtension_2183_, 2);
lean_inc(v_decl_2114_);
lean_inc_ref(v_env_2176_);
v___x_2186_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2176_, v_decl_2114_, v_asyncMode_2185_);
if (v___x_2186_ == 0)
{
lean_object* v_toAttributeImplCore_2187_; lean_object* v_name_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
lean_inc_ref(v_attr_2184_);
lean_dec_ref(v_attr_2113_);
v_toAttributeImplCore_2187_ = lean_ctor_get(v_attr_2184_, 0);
lean_inc_ref(v_toAttributeImplCore_2187_);
lean_dec_ref(v_attr_2184_);
v_name_2188_ = lean_ctor_get(v_toAttributeImplCore_2187_, 1);
lean_inc(v_name_2188_);
lean_dec_ref(v_toAttributeImplCore_2187_);
v___x_2189_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2176_);
v___x_2190_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_name_2188_, v_decl_2114_, v___x_2189_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_);
return v___x_2190_;
}
else
{
lean_dec_ref(v_env_2176_);
v___y_2153_ = v___y_2179_;
v___y_2154_ = v___y_2181_;
goto v___jp_2152_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14___boxed(lean_object* v_attr_2196_, lean_object* v_decl_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_){
_start:
{
lean_object* v_res_2203_; 
v_res_2203_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v_attr_2196_, v_decl_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
return v_res_2203_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___lam__0(lean_object* v___y_2204_, uint8_t v_isExporting_2205_, lean_object* v___x_2206_, lean_object* v___y_2207_, lean_object* v___x_2208_, lean_object* v_a_x3f_2209_){
_start:
{
lean_object* v___x_2211_; lean_object* v_env_2212_; lean_object* v_nextMacroScope_2213_; lean_object* v_ngen_2214_; lean_object* v_auxDeclNGen_2215_; lean_object* v_traceState_2216_; lean_object* v_recordedDeps_2217_; lean_object* v_messages_2218_; lean_object* v_infoState_2219_; lean_object* v_snapshotTasks_2220_; lean_object* v___x_2222_; uint8_t v_isShared_2223_; uint8_t v_isSharedCheck_2245_; 
v___x_2211_ = lean_st_ref_take(v___y_2204_);
v_env_2212_ = lean_ctor_get(v___x_2211_, 0);
v_nextMacroScope_2213_ = lean_ctor_get(v___x_2211_, 1);
v_ngen_2214_ = lean_ctor_get(v___x_2211_, 2);
v_auxDeclNGen_2215_ = lean_ctor_get(v___x_2211_, 3);
v_traceState_2216_ = lean_ctor_get(v___x_2211_, 4);
v_recordedDeps_2217_ = lean_ctor_get(v___x_2211_, 6);
v_messages_2218_ = lean_ctor_get(v___x_2211_, 7);
v_infoState_2219_ = lean_ctor_get(v___x_2211_, 8);
v_snapshotTasks_2220_ = lean_ctor_get(v___x_2211_, 9);
v_isSharedCheck_2245_ = !lean_is_exclusive(v___x_2211_);
if (v_isSharedCheck_2245_ == 0)
{
lean_object* v_unused_2246_; 
v_unused_2246_ = lean_ctor_get(v___x_2211_, 5);
lean_dec(v_unused_2246_);
v___x_2222_ = v___x_2211_;
v_isShared_2223_ = v_isSharedCheck_2245_;
goto v_resetjp_2221_;
}
else
{
lean_inc(v_snapshotTasks_2220_);
lean_inc(v_infoState_2219_);
lean_inc(v_messages_2218_);
lean_inc(v_recordedDeps_2217_);
lean_inc(v_traceState_2216_);
lean_inc(v_auxDeclNGen_2215_);
lean_inc(v_ngen_2214_);
lean_inc(v_nextMacroScope_2213_);
lean_inc(v_env_2212_);
lean_dec(v___x_2211_);
v___x_2222_ = lean_box(0);
v_isShared_2223_ = v_isSharedCheck_2245_;
goto v_resetjp_2221_;
}
v_resetjp_2221_:
{
lean_object* v___x_2224_; lean_object* v___x_2226_; 
v___x_2224_ = l_Lean_Environment_setExporting(v_env_2212_, v_isExporting_2205_);
if (v_isShared_2223_ == 0)
{
lean_ctor_set(v___x_2222_, 5, v___x_2206_);
lean_ctor_set(v___x_2222_, 0, v___x_2224_);
v___x_2226_ = v___x_2222_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v___x_2224_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_nextMacroScope_2213_);
lean_ctor_set(v_reuseFailAlloc_2244_, 2, v_ngen_2214_);
lean_ctor_set(v_reuseFailAlloc_2244_, 3, v_auxDeclNGen_2215_);
lean_ctor_set(v_reuseFailAlloc_2244_, 4, v_traceState_2216_);
lean_ctor_set(v_reuseFailAlloc_2244_, 5, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2244_, 6, v_recordedDeps_2217_);
lean_ctor_set(v_reuseFailAlloc_2244_, 7, v_messages_2218_);
lean_ctor_set(v_reuseFailAlloc_2244_, 8, v_infoState_2219_);
lean_ctor_set(v_reuseFailAlloc_2244_, 9, v_snapshotTasks_2220_);
v___x_2226_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v_mctx_2229_; lean_object* v_zetaDeltaFVarIds_2230_; lean_object* v_postponed_2231_; lean_object* v_diag_2232_; lean_object* v___x_2234_; uint8_t v_isShared_2235_; uint8_t v_isSharedCheck_2242_; 
v___x_2227_ = lean_st_ref_put(v___y_2204_, v___x_2226_);
v___x_2228_ = lean_st_ref_take(v___y_2207_);
v_mctx_2229_ = lean_ctor_get(v___x_2228_, 0);
v_zetaDeltaFVarIds_2230_ = lean_ctor_get(v___x_2228_, 2);
v_postponed_2231_ = lean_ctor_get(v___x_2228_, 3);
v_diag_2232_ = lean_ctor_get(v___x_2228_, 4);
v_isSharedCheck_2242_ = !lean_is_exclusive(v___x_2228_);
if (v_isSharedCheck_2242_ == 0)
{
lean_object* v_unused_2243_; 
v_unused_2243_ = lean_ctor_get(v___x_2228_, 1);
lean_dec(v_unused_2243_);
v___x_2234_ = v___x_2228_;
v_isShared_2235_ = v_isSharedCheck_2242_;
goto v_resetjp_2233_;
}
else
{
lean_inc(v_diag_2232_);
lean_inc(v_postponed_2231_);
lean_inc(v_zetaDeltaFVarIds_2230_);
lean_inc(v_mctx_2229_);
lean_dec(v___x_2228_);
v___x_2234_ = lean_box(0);
v_isShared_2235_ = v_isSharedCheck_2242_;
goto v_resetjp_2233_;
}
v_resetjp_2233_:
{
lean_object* v___x_2236_; lean_object* v___x_2238_; 
v___x_2236_ = lean_box(0);
if (v_isShared_2235_ == 0)
{
lean_ctor_set(v___x_2234_, 1, v___x_2208_);
v___x_2238_ = v___x_2234_;
goto v_reusejp_2237_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v_mctx_2229_);
lean_ctor_set(v_reuseFailAlloc_2241_, 1, v___x_2208_);
lean_ctor_set(v_reuseFailAlloc_2241_, 2, v_zetaDeltaFVarIds_2230_);
lean_ctor_set(v_reuseFailAlloc_2241_, 3, v_postponed_2231_);
lean_ctor_set(v_reuseFailAlloc_2241_, 4, v_diag_2232_);
v___x_2238_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2237_;
}
v_reusejp_2237_:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2239_ = lean_st_ref_put(v___y_2207_, v___x_2238_);
v___x_2240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2240_, 0, v___x_2236_);
return v___x_2240_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___lam__0___boxed(lean_object* v___y_2247_, lean_object* v_isExporting_2248_, lean_object* v___x_2249_, lean_object* v___y_2250_, lean_object* v___x_2251_, lean_object* v_a_x3f_2252_, lean_object* v___y_2253_){
_start:
{
uint8_t v_isExporting_boxed_2254_; lean_object* v_res_2255_; 
v_isExporting_boxed_2254_ = lean_unbox(v_isExporting_2248_);
v_res_2255_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___lam__0(v___y_2247_, v_isExporting_boxed_2254_, v___x_2249_, v___y_2250_, v___x_2251_, v_a_x3f_2252_);
lean_dec(v_a_x3f_2252_);
lean_dec(v___y_2250_);
lean_dec(v___y_2247_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(lean_object* v_x_2256_, uint8_t v_isExporting_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_){
_start:
{
lean_object* v___x_2263_; lean_object* v_env_2264_; lean_object* v___x_2265_; uint8_t v_isModule_2266_; 
v___x_2263_ = lean_st_ref_get(v___y_2261_);
v_env_2264_ = lean_ctor_get(v___x_2263_, 0);
lean_inc_ref(v_env_2264_);
lean_dec(v___x_2263_);
v___x_2265_ = l_Lean_Environment_header(v_env_2264_);
v_isModule_2266_ = lean_ctor_get_uint8(v___x_2265_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2265_);
if (v_isModule_2266_ == 0)
{
lean_object* v___x_2267_; 
lean_dec_ref(v_env_2264_);
lean_inc(v___y_2261_);
lean_inc_ref(v___y_2260_);
lean_inc(v___y_2259_);
lean_inc_ref(v___y_2258_);
v___x_2267_ = lean_apply_5(v_x_2256_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, lean_box(0));
return v___x_2267_;
}
else
{
uint8_t v_isExporting_2268_; 
v_isExporting_2268_ = lean_ctor_get_uint8(v_env_2264_, sizeof(void*)*13);
lean_dec_ref(v_env_2264_);
if (v_isExporting_2257_ == 0)
{
if (v_isExporting_2268_ == 0)
{
lean_object* v___x_2335_; 
lean_inc(v___y_2261_);
lean_inc_ref(v___y_2260_);
lean_inc(v___y_2259_);
lean_inc_ref(v___y_2258_);
v___x_2335_ = lean_apply_5(v_x_2256_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, lean_box(0));
return v___x_2335_;
}
else
{
goto v___jp_2269_;
}
}
else
{
if (v_isExporting_2268_ == 0)
{
goto v___jp_2269_;
}
else
{
lean_object* v___x_2336_; 
lean_inc(v___y_2261_);
lean_inc_ref(v___y_2260_);
lean_inc(v___y_2259_);
lean_inc_ref(v___y_2258_);
v___x_2336_ = lean_apply_5(v_x_2256_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, lean_box(0));
return v___x_2336_;
}
}
v___jp_2269_:
{
lean_object* v___x_2270_; lean_object* v_env_2271_; lean_object* v_nextMacroScope_2272_; lean_object* v_ngen_2273_; lean_object* v_auxDeclNGen_2274_; lean_object* v_traceState_2275_; lean_object* v_recordedDeps_2276_; lean_object* v_messages_2277_; lean_object* v_infoState_2278_; lean_object* v_snapshotTasks_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2333_; 
v___x_2270_ = lean_st_ref_take(v___y_2261_);
v_env_2271_ = lean_ctor_get(v___x_2270_, 0);
v_nextMacroScope_2272_ = lean_ctor_get(v___x_2270_, 1);
v_ngen_2273_ = lean_ctor_get(v___x_2270_, 2);
v_auxDeclNGen_2274_ = lean_ctor_get(v___x_2270_, 3);
v_traceState_2275_ = lean_ctor_get(v___x_2270_, 4);
v_recordedDeps_2276_ = lean_ctor_get(v___x_2270_, 6);
v_messages_2277_ = lean_ctor_get(v___x_2270_, 7);
v_infoState_2278_ = lean_ctor_get(v___x_2270_, 8);
v_snapshotTasks_2279_ = lean_ctor_get(v___x_2270_, 9);
v_isSharedCheck_2333_ = !lean_is_exclusive(v___x_2270_);
if (v_isSharedCheck_2333_ == 0)
{
lean_object* v_unused_2334_; 
v_unused_2334_ = lean_ctor_get(v___x_2270_, 5);
lean_dec(v_unused_2334_);
v___x_2281_ = v___x_2270_;
v_isShared_2282_ = v_isSharedCheck_2333_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_snapshotTasks_2279_);
lean_inc(v_infoState_2278_);
lean_inc(v_messages_2277_);
lean_inc(v_recordedDeps_2276_);
lean_inc(v_traceState_2275_);
lean_inc(v_auxDeclNGen_2274_);
lean_inc(v_ngen_2273_);
lean_inc(v_nextMacroScope_2272_);
lean_inc(v_env_2271_);
lean_dec(v___x_2270_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2333_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2286_; 
v___x_2283_ = l_Lean_Environment_setExporting(v_env_2271_, v_isExporting_2257_);
v___x_2284_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 5, v___x_2284_);
lean_ctor_set(v___x_2281_, 0, v___x_2283_);
v___x_2286_ = v___x_2281_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2332_; 
v_reuseFailAlloc_2332_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2332_, 0, v___x_2283_);
lean_ctor_set(v_reuseFailAlloc_2332_, 1, v_nextMacroScope_2272_);
lean_ctor_set(v_reuseFailAlloc_2332_, 2, v_ngen_2273_);
lean_ctor_set(v_reuseFailAlloc_2332_, 3, v_auxDeclNGen_2274_);
lean_ctor_set(v_reuseFailAlloc_2332_, 4, v_traceState_2275_);
lean_ctor_set(v_reuseFailAlloc_2332_, 5, v___x_2284_);
lean_ctor_set(v_reuseFailAlloc_2332_, 6, v_recordedDeps_2276_);
lean_ctor_set(v_reuseFailAlloc_2332_, 7, v_messages_2277_);
lean_ctor_set(v_reuseFailAlloc_2332_, 8, v_infoState_2278_);
lean_ctor_set(v_reuseFailAlloc_2332_, 9, v_snapshotTasks_2279_);
v___x_2286_ = v_reuseFailAlloc_2332_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v_mctx_2289_; lean_object* v_zetaDeltaFVarIds_2290_; lean_object* v_postponed_2291_; lean_object* v_diag_2292_; lean_object* v___x_2294_; uint8_t v_isShared_2295_; uint8_t v_isSharedCheck_2330_; 
v___x_2287_ = lean_st_ref_put(v___y_2261_, v___x_2286_);
v___x_2288_ = lean_st_ref_take(v___y_2259_);
v_mctx_2289_ = lean_ctor_get(v___x_2288_, 0);
v_zetaDeltaFVarIds_2290_ = lean_ctor_get(v___x_2288_, 2);
v_postponed_2291_ = lean_ctor_get(v___x_2288_, 3);
v_diag_2292_ = lean_ctor_get(v___x_2288_, 4);
v_isSharedCheck_2330_ = !lean_is_exclusive(v___x_2288_);
if (v_isSharedCheck_2330_ == 0)
{
lean_object* v_unused_2331_; 
v_unused_2331_ = lean_ctor_get(v___x_2288_, 1);
lean_dec(v_unused_2331_);
v___x_2294_ = v___x_2288_;
v_isShared_2295_ = v_isSharedCheck_2330_;
goto v_resetjp_2293_;
}
else
{
lean_inc(v_diag_2292_);
lean_inc(v_postponed_2291_);
lean_inc(v_zetaDeltaFVarIds_2290_);
lean_inc(v_mctx_2289_);
lean_dec(v___x_2288_);
v___x_2294_ = lean_box(0);
v_isShared_2295_ = v_isSharedCheck_2330_;
goto v_resetjp_2293_;
}
v_resetjp_2293_:
{
lean_object* v___x_2296_; lean_object* v___x_2298_; 
v___x_2296_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5);
if (v_isShared_2295_ == 0)
{
lean_ctor_set(v___x_2294_, 1, v___x_2296_);
v___x_2298_ = v___x_2294_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2329_; 
v_reuseFailAlloc_2329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2329_, 0, v_mctx_2289_);
lean_ctor_set(v_reuseFailAlloc_2329_, 1, v___x_2296_);
lean_ctor_set(v_reuseFailAlloc_2329_, 2, v_zetaDeltaFVarIds_2290_);
lean_ctor_set(v_reuseFailAlloc_2329_, 3, v_postponed_2291_);
lean_ctor_set(v_reuseFailAlloc_2329_, 4, v_diag_2292_);
v___x_2298_ = v_reuseFailAlloc_2329_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
lean_object* v___x_2299_; lean_object* v_r_2300_; 
v___x_2299_ = lean_st_ref_put(v___y_2259_, v___x_2298_);
lean_inc(v___y_2261_);
lean_inc_ref(v___y_2260_);
lean_inc(v___y_2259_);
lean_inc_ref(v___y_2258_);
v_r_2300_ = lean_apply_5(v_x_2256_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, lean_box(0));
if (lean_obj_tag(v_r_2300_) == 0)
{
lean_object* v_a_2301_; lean_object* v___x_2303_; uint8_t v_isShared_2304_; uint8_t v_isSharedCheck_2317_; 
v_a_2301_ = lean_ctor_get(v_r_2300_, 0);
v_isSharedCheck_2317_ = !lean_is_exclusive(v_r_2300_);
if (v_isSharedCheck_2317_ == 0)
{
v___x_2303_ = v_r_2300_;
v_isShared_2304_ = v_isSharedCheck_2317_;
goto v_resetjp_2302_;
}
else
{
lean_inc(v_a_2301_);
lean_dec(v_r_2300_);
v___x_2303_ = lean_box(0);
v_isShared_2304_ = v_isSharedCheck_2317_;
goto v_resetjp_2302_;
}
v_resetjp_2302_:
{
lean_object* v___x_2306_; 
lean_inc(v_a_2301_);
if (v_isShared_2304_ == 0)
{
lean_ctor_set_tag(v___x_2303_, 1);
v___x_2306_ = v___x_2303_;
goto v_reusejp_2305_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v_a_2301_);
v___x_2306_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2305_;
}
v_reusejp_2305_:
{
lean_object* v___x_2307_; lean_object* v___x_2309_; uint8_t v_isShared_2310_; uint8_t v_isSharedCheck_2314_; 
v___x_2307_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___lam__0(v___y_2261_, v_isExporting_2268_, v___x_2284_, v___y_2259_, v___x_2296_, v___x_2306_);
lean_dec_ref(v___x_2306_);
v_isSharedCheck_2314_ = !lean_is_exclusive(v___x_2307_);
if (v_isSharedCheck_2314_ == 0)
{
lean_object* v_unused_2315_; 
v_unused_2315_ = lean_ctor_get(v___x_2307_, 0);
lean_dec(v_unused_2315_);
v___x_2309_ = v___x_2307_;
v_isShared_2310_ = v_isSharedCheck_2314_;
goto v_resetjp_2308_;
}
else
{
lean_dec(v___x_2307_);
v___x_2309_ = lean_box(0);
v_isShared_2310_ = v_isSharedCheck_2314_;
goto v_resetjp_2308_;
}
v_resetjp_2308_:
{
lean_object* v___x_2312_; 
if (v_isShared_2310_ == 0)
{
lean_ctor_set(v___x_2309_, 0, v_a_2301_);
v___x_2312_ = v___x_2309_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2313_; 
v_reuseFailAlloc_2313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2313_, 0, v_a_2301_);
v___x_2312_ = v_reuseFailAlloc_2313_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
return v___x_2312_;
}
}
}
}
}
else
{
lean_object* v_a_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2327_; 
v_a_2318_ = lean_ctor_get(v_r_2300_, 0);
lean_inc(v_a_2318_);
lean_dec_ref_known(v_r_2300_, 1);
v___x_2319_ = lean_box(0);
v___x_2320_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___lam__0(v___y_2261_, v_isExporting_2268_, v___x_2284_, v___y_2259_, v___x_2296_, v___x_2319_);
v_isSharedCheck_2327_ = !lean_is_exclusive(v___x_2320_);
if (v_isSharedCheck_2327_ == 0)
{
lean_object* v_unused_2328_; 
v_unused_2328_ = lean_ctor_get(v___x_2320_, 0);
lean_dec(v_unused_2328_);
v___x_2322_ = v___x_2320_;
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
else
{
lean_dec(v___x_2320_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2325_; 
if (v_isShared_2323_ == 0)
{
lean_ctor_set_tag(v___x_2322_, 1);
lean_ctor_set(v___x_2322_, 0, v_a_2318_);
v___x_2325_ = v___x_2322_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_a_2318_);
v___x_2325_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
return v___x_2325_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg___boxed(lean_object* v_x_2337_, lean_object* v_isExporting_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_){
_start:
{
uint8_t v_isExporting_boxed_2344_; lean_object* v_res_2345_; 
v_isExporting_boxed_2344_ = lean_unbox(v_isExporting_2338_);
v_res_2345_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(v_x_2337_, v_isExporting_boxed_2344_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_);
lean_dec(v___y_2342_);
lean_dec_ref(v___y_2341_);
lean_dec(v___y_2340_);
lean_dec_ref(v___y_2339_);
return v_res_2345_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtorHet___closed__3(void){
_start:
{
lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; 
v___x_2349_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__2));
v___x_2350_ = lean_unsigned_to_nat(58u);
v___x_2351_ = lean_unsigned_to_nat(33u);
v___x_2352_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__1));
v___x_2353_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_2354_ = l_mkPanicMessageWithDecl(v___x_2353_, v___x_2352_, v___x_2351_, v___x_2350_, v___x_2349_);
return v___x_2354_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtorHet___closed__5(void){
_start:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; 
v___x_2356_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__4));
v___x_2357_ = lean_unsigned_to_nat(60u);
v___x_2358_ = lean_unsigned_to_nat(30u);
v___x_2359_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__1));
v___x_2360_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_2361_ = l_mkPanicMessageWithDecl(v___x_2360_, v___x_2359_, v___x_2358_, v___x_2357_, v___x_2356_);
return v___x_2361_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet(lean_object* v_declName_2362_, lean_object* v_indName_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_){
_start:
{
lean_object* v___x_2369_; 
lean_inc(v_indName_2363_);
v___x_2369_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_indName_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
if (lean_obj_tag(v___x_2369_) == 0)
{
lean_object* v_a_2370_; 
v_a_2370_ = lean_ctor_get(v___x_2369_, 0);
lean_inc(v_a_2370_);
lean_dec_ref_known(v___x_2369_, 1);
if (lean_obj_tag(v_a_2370_) == 5)
{
lean_object* v_val_2371_; lean_object* v___x_2373_; uint8_t v_isShared_2374_; uint8_t v_isSharedCheck_2561_; 
v_val_2371_ = lean_ctor_get(v_a_2370_, 0);
v_isSharedCheck_2561_ = !lean_is_exclusive(v_a_2370_);
if (v_isSharedCheck_2561_ == 0)
{
v___x_2373_ = v_a_2370_;
v_isShared_2374_ = v_isSharedCheck_2561_;
goto v_resetjp_2372_;
}
else
{
lean_inc(v_val_2371_);
lean_dec(v_a_2370_);
v___x_2373_ = lean_box(0);
v_isShared_2374_ = v_isSharedCheck_2561_;
goto v_resetjp_2372_;
}
v_resetjp_2372_:
{
lean_object* v___x_2375_; lean_object* v___x_2376_; 
lean_inc(v_indName_2363_);
v___x_2375_ = l_Lean_mkCasesOnName(v_indName_2363_);
lean_inc(v___x_2375_);
v___x_2376_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v___x_2375_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
if (lean_obj_tag(v___x_2376_) == 0)
{
lean_object* v_a_2377_; lean_object* v_name_2378_; lean_object* v_levelParams_2379_; lean_object* v_type_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; 
v_a_2377_ = lean_ctor_get(v___x_2376_, 0);
lean_inc(v_a_2377_);
lean_dec_ref_known(v___x_2376_, 1);
v_name_2378_ = lean_ctor_get(v_a_2377_, 0);
lean_inc(v_name_2378_);
v_levelParams_2379_ = lean_ctor_get(v_a_2377_, 1);
lean_inc_n(v_levelParams_2379_, 2);
v_type_2380_ = lean_ctor_get(v_a_2377_, 2);
lean_inc_ref(v_type_2380_);
lean_dec(v_a_2377_);
v___x_2381_ = lean_box(0);
v___x_2382_ = l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(v_levelParams_2379_, v___x_2381_);
if (lean_obj_tag(v___x_2382_) == 0)
{
lean_object* v___x_2383_; lean_object* v___x_2384_; 
lean_dec_ref(v_type_2380_);
lean_dec(v_levelParams_2379_);
lean_dec(v_name_2378_);
lean_dec(v___x_2375_);
lean_del_object(v___x_2373_);
lean_dec_ref(v_val_2371_);
lean_dec(v_indName_2363_);
lean_dec(v_declName_2362_);
v___x_2383_ = lean_obj_once(&l_Lean_mkCasesOnSameCtorHet___closed__3, &l_Lean_mkCasesOnSameCtorHet___closed__3_once, _init_l_Lean_mkCasesOnSameCtorHet___closed__3);
v___x_2384_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3(v___x_2383_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
return v___x_2384_;
}
else
{
lean_object* v_head_2385_; lean_object* v_tail_2386_; lean_object* v_numParams_2387_; lean_object* v_numIndices_2388_; lean_object* v_ctors_2389_; lean_object* v___f_2390_; lean_object* v___x_2392_; 
v_head_2385_ = lean_ctor_get(v___x_2382_, 0);
lean_inc(v_head_2385_);
v_tail_2386_ = lean_ctor_get(v___x_2382_, 1);
lean_inc(v_tail_2386_);
v_numParams_2387_ = lean_ctor_get(v_val_2371_, 1);
lean_inc_n(v_numParams_2387_, 2);
v_numIndices_2388_ = lean_ctor_get(v_val_2371_, 2);
lean_inc(v_numIndices_2388_);
v_ctors_2389_ = lean_ctor_get(v_val_2371_, 4);
lean_inc(v_ctors_2389_);
v___f_2390_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__6___boxed), 17, 10);
lean_closure_set(v___f_2390_, 0, v_numIndices_2388_);
lean_closure_set(v___f_2390_, 1, v_head_2385_);
lean_closure_set(v___f_2390_, 2, v_ctors_2389_);
lean_closure_set(v___f_2390_, 3, v_indName_2363_);
lean_closure_set(v___f_2390_, 4, v_tail_2386_);
lean_closure_set(v___f_2390_, 5, v_name_2378_);
lean_closure_set(v___f_2390_, 6, v___x_2382_);
lean_closure_set(v___f_2390_, 7, v_numParams_2387_);
lean_closure_set(v___f_2390_, 8, v_val_2371_);
lean_closure_set(v___f_2390_, 9, v___x_2375_);
if (v_isShared_2374_ == 0)
{
lean_ctor_set_tag(v___x_2373_, 1);
lean_ctor_set(v___x_2373_, 0, v_numParams_2387_);
v___x_2392_ = v___x_2373_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v_numParams_2387_);
v___x_2392_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
uint8_t v___x_2393_; lean_object* v___x_2394_; 
v___x_2393_ = 0;
v___x_2394_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_type_2380_, v___x_2392_, v___f_2390_, v___x_2393_, v___x_2393_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
if (lean_obj_tag(v___x_2394_) == 0)
{
lean_object* v_a_2395_; lean_object* v___x_2396_; lean_object* v___f_2397_; uint8_t v___y_2399_; uint8_t v___x_2542_; 
v_a_2395_ = lean_ctor_get(v___x_2394_, 0);
lean_inc(v_a_2395_);
lean_dec_ref_known(v___x_2394_, 1);
v___x_2396_ = lean_box(v___x_2393_);
lean_inc(v_declName_2362_);
v___f_2397_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtorHet___lam__7___boxed), 9, 4);
lean_closure_set(v___f_2397_, 0, v_a_2395_);
lean_closure_set(v___f_2397_, 1, v_declName_2362_);
lean_closure_set(v___f_2397_, 2, v_levelParams_2379_);
lean_closure_set(v___f_2397_, 3, v___x_2396_);
v___x_2542_ = l_Lean_isPrivateName(v_declName_2362_);
if (v___x_2542_ == 0)
{
uint8_t v___x_2543_; 
v___x_2543_ = 1;
v___y_2399_ = v___x_2543_;
goto v___jp_2398_;
}
else
{
v___y_2399_ = v___x_2393_;
goto v___jp_2398_;
}
v___jp_2398_:
{
lean_object* v___x_2400_; 
v___x_2400_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(v___f_2397_, v___y_2399_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
if (lean_obj_tag(v___x_2400_) == 0)
{
lean_object* v___x_2401_; lean_object* v_env_2402_; lean_object* v_nextMacroScope_2403_; lean_object* v_ngen_2404_; lean_object* v_auxDeclNGen_2405_; lean_object* v_traceState_2406_; lean_object* v_recordedDeps_2407_; lean_object* v_messages_2408_; lean_object* v_infoState_2409_; lean_object* v_snapshotTasks_2410_; lean_object* v___x_2412_; uint8_t v_isShared_2413_; uint8_t v_isSharedCheck_2540_; 
lean_dec_ref_known(v___x_2400_, 1);
v___x_2401_ = lean_st_ref_take(v_a_2367_);
v_env_2402_ = lean_ctor_get(v___x_2401_, 0);
v_nextMacroScope_2403_ = lean_ctor_get(v___x_2401_, 1);
v_ngen_2404_ = lean_ctor_get(v___x_2401_, 2);
v_auxDeclNGen_2405_ = lean_ctor_get(v___x_2401_, 3);
v_traceState_2406_ = lean_ctor_get(v___x_2401_, 4);
v_recordedDeps_2407_ = lean_ctor_get(v___x_2401_, 6);
v_messages_2408_ = lean_ctor_get(v___x_2401_, 7);
v_infoState_2409_ = lean_ctor_get(v___x_2401_, 8);
v_snapshotTasks_2410_ = lean_ctor_get(v___x_2401_, 9);
v_isSharedCheck_2540_ = !lean_is_exclusive(v___x_2401_);
if (v_isSharedCheck_2540_ == 0)
{
lean_object* v_unused_2541_; 
v_unused_2541_ = lean_ctor_get(v___x_2401_, 5);
lean_dec(v_unused_2541_);
v___x_2412_ = v___x_2401_;
v_isShared_2413_ = v_isSharedCheck_2540_;
goto v_resetjp_2411_;
}
else
{
lean_inc(v_snapshotTasks_2410_);
lean_inc(v_infoState_2409_);
lean_inc(v_messages_2408_);
lean_inc(v_recordedDeps_2407_);
lean_inc(v_traceState_2406_);
lean_inc(v_auxDeclNGen_2405_);
lean_inc(v_ngen_2404_);
lean_inc(v_nextMacroScope_2403_);
lean_inc(v_env_2402_);
lean_dec(v___x_2401_);
v___x_2412_ = lean_box(0);
v_isShared_2413_ = v_isSharedCheck_2540_;
goto v_resetjp_2411_;
}
v_resetjp_2411_:
{
lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2417_; 
lean_inc(v_declName_2362_);
v___x_2414_ = l_Lean_Meta_markMatcherLike(v_env_2402_, v_declName_2362_);
v___x_2415_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1);
if (v_isShared_2413_ == 0)
{
lean_ctor_set(v___x_2412_, 5, v___x_2415_);
lean_ctor_set(v___x_2412_, 0, v___x_2414_);
v___x_2417_ = v___x_2412_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v___x_2414_);
lean_ctor_set(v_reuseFailAlloc_2539_, 1, v_nextMacroScope_2403_);
lean_ctor_set(v_reuseFailAlloc_2539_, 2, v_ngen_2404_);
lean_ctor_set(v_reuseFailAlloc_2539_, 3, v_auxDeclNGen_2405_);
lean_ctor_set(v_reuseFailAlloc_2539_, 4, v_traceState_2406_);
lean_ctor_set(v_reuseFailAlloc_2539_, 5, v___x_2415_);
lean_ctor_set(v_reuseFailAlloc_2539_, 6, v_recordedDeps_2407_);
lean_ctor_set(v_reuseFailAlloc_2539_, 7, v_messages_2408_);
lean_ctor_set(v_reuseFailAlloc_2539_, 8, v_infoState_2409_);
lean_ctor_set(v_reuseFailAlloc_2539_, 9, v_snapshotTasks_2410_);
v___x_2417_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v_mctx_2420_; lean_object* v_zetaDeltaFVarIds_2421_; lean_object* v_postponed_2422_; lean_object* v_diag_2423_; lean_object* v___x_2425_; uint8_t v_isShared_2426_; uint8_t v_isSharedCheck_2537_; 
v___x_2418_ = lean_st_ref_put(v_a_2367_, v___x_2417_);
v___x_2419_ = lean_st_ref_take(v_a_2365_);
v_mctx_2420_ = lean_ctor_get(v___x_2419_, 0);
v_zetaDeltaFVarIds_2421_ = lean_ctor_get(v___x_2419_, 2);
v_postponed_2422_ = lean_ctor_get(v___x_2419_, 3);
v_diag_2423_ = lean_ctor_get(v___x_2419_, 4);
v_isSharedCheck_2537_ = !lean_is_exclusive(v___x_2419_);
if (v_isSharedCheck_2537_ == 0)
{
lean_object* v_unused_2538_; 
v_unused_2538_ = lean_ctor_get(v___x_2419_, 1);
lean_dec(v_unused_2538_);
v___x_2425_ = v___x_2419_;
v_isShared_2426_ = v_isSharedCheck_2537_;
goto v_resetjp_2424_;
}
else
{
lean_inc(v_diag_2423_);
lean_inc(v_postponed_2422_);
lean_inc(v_zetaDeltaFVarIds_2421_);
lean_inc(v_mctx_2420_);
lean_dec(v___x_2419_);
v___x_2425_ = lean_box(0);
v_isShared_2426_ = v_isSharedCheck_2537_;
goto v_resetjp_2424_;
}
v_resetjp_2424_:
{
lean_object* v___x_2427_; lean_object* v___x_2429_; 
v___x_2427_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5);
if (v_isShared_2426_ == 0)
{
lean_ctor_set(v___x_2425_, 1, v___x_2427_);
v___x_2429_ = v___x_2425_;
goto v_reusejp_2428_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_mctx_2420_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v___x_2427_);
lean_ctor_set(v_reuseFailAlloc_2536_, 2, v_zetaDeltaFVarIds_2421_);
lean_ctor_set(v_reuseFailAlloc_2536_, 3, v_postponed_2422_);
lean_ctor_set(v_reuseFailAlloc_2536_, 4, v_diag_2423_);
v___x_2429_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2428_;
}
v_reusejp_2428_:
{
lean_object* v___x_2430_; lean_object* v___x_2431_; lean_object* v_env_2432_; lean_object* v_nextMacroScope_2433_; lean_object* v_ngen_2434_; lean_object* v_auxDeclNGen_2435_; lean_object* v_traceState_2436_; lean_object* v_recordedDeps_2437_; lean_object* v_messages_2438_; lean_object* v_infoState_2439_; lean_object* v_snapshotTasks_2440_; lean_object* v___x_2442_; uint8_t v_isShared_2443_; uint8_t v_isSharedCheck_2534_; 
v___x_2430_ = lean_st_ref_put(v_a_2365_, v___x_2429_);
v___x_2431_ = lean_st_ref_take(v_a_2367_);
v_env_2432_ = lean_ctor_get(v___x_2431_, 0);
v_nextMacroScope_2433_ = lean_ctor_get(v___x_2431_, 1);
v_ngen_2434_ = lean_ctor_get(v___x_2431_, 2);
v_auxDeclNGen_2435_ = lean_ctor_get(v___x_2431_, 3);
v_traceState_2436_ = lean_ctor_get(v___x_2431_, 4);
v_recordedDeps_2437_ = lean_ctor_get(v___x_2431_, 6);
v_messages_2438_ = lean_ctor_get(v___x_2431_, 7);
v_infoState_2439_ = lean_ctor_get(v___x_2431_, 8);
v_snapshotTasks_2440_ = lean_ctor_get(v___x_2431_, 9);
v_isSharedCheck_2534_ = !lean_is_exclusive(v___x_2431_);
if (v_isSharedCheck_2534_ == 0)
{
lean_object* v_unused_2535_; 
v_unused_2535_ = lean_ctor_get(v___x_2431_, 5);
lean_dec(v_unused_2535_);
v___x_2442_ = v___x_2431_;
v_isShared_2443_ = v_isSharedCheck_2534_;
goto v_resetjp_2441_;
}
else
{
lean_inc(v_snapshotTasks_2440_);
lean_inc(v_infoState_2439_);
lean_inc(v_messages_2438_);
lean_inc(v_recordedDeps_2437_);
lean_inc(v_traceState_2436_);
lean_inc(v_auxDeclNGen_2435_);
lean_inc(v_ngen_2434_);
lean_inc(v_nextMacroScope_2433_);
lean_inc(v_env_2432_);
lean_dec(v___x_2431_);
v___x_2442_ = lean_box(0);
v_isShared_2443_ = v_isSharedCheck_2534_;
goto v_resetjp_2441_;
}
v_resetjp_2441_:
{
lean_object* v___x_2444_; lean_object* v___x_2446_; 
lean_inc(v_declName_2362_);
v___x_2444_ = l_Lean_markAuxRecursor(v_env_2432_, v_declName_2362_);
if (v_isShared_2443_ == 0)
{
lean_ctor_set(v___x_2442_, 5, v___x_2415_);
lean_ctor_set(v___x_2442_, 0, v___x_2444_);
v___x_2446_ = v___x_2442_;
goto v_reusejp_2445_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v___x_2444_);
lean_ctor_set(v_reuseFailAlloc_2533_, 1, v_nextMacroScope_2433_);
lean_ctor_set(v_reuseFailAlloc_2533_, 2, v_ngen_2434_);
lean_ctor_set(v_reuseFailAlloc_2533_, 3, v_auxDeclNGen_2435_);
lean_ctor_set(v_reuseFailAlloc_2533_, 4, v_traceState_2436_);
lean_ctor_set(v_reuseFailAlloc_2533_, 5, v___x_2415_);
lean_ctor_set(v_reuseFailAlloc_2533_, 6, v_recordedDeps_2437_);
lean_ctor_set(v_reuseFailAlloc_2533_, 7, v_messages_2438_);
lean_ctor_set(v_reuseFailAlloc_2533_, 8, v_infoState_2439_);
lean_ctor_set(v_reuseFailAlloc_2533_, 9, v_snapshotTasks_2440_);
v___x_2446_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2445_;
}
v_reusejp_2445_:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; lean_object* v_mctx_2449_; lean_object* v_zetaDeltaFVarIds_2450_; lean_object* v_postponed_2451_; lean_object* v_diag_2452_; lean_object* v___x_2454_; uint8_t v_isShared_2455_; uint8_t v_isSharedCheck_2531_; 
v___x_2447_ = lean_st_ref_put(v_a_2367_, v___x_2446_);
v___x_2448_ = lean_st_ref_take(v_a_2365_);
v_mctx_2449_ = lean_ctor_get(v___x_2448_, 0);
v_zetaDeltaFVarIds_2450_ = lean_ctor_get(v___x_2448_, 2);
v_postponed_2451_ = lean_ctor_get(v___x_2448_, 3);
v_diag_2452_ = lean_ctor_get(v___x_2448_, 4);
v_isSharedCheck_2531_ = !lean_is_exclusive(v___x_2448_);
if (v_isSharedCheck_2531_ == 0)
{
lean_object* v_unused_2532_; 
v_unused_2532_ = lean_ctor_get(v___x_2448_, 1);
lean_dec(v_unused_2532_);
v___x_2454_ = v___x_2448_;
v_isShared_2455_ = v_isSharedCheck_2531_;
goto v_resetjp_2453_;
}
else
{
lean_inc(v_diag_2452_);
lean_inc(v_postponed_2451_);
lean_inc(v_zetaDeltaFVarIds_2450_);
lean_inc(v_mctx_2449_);
lean_dec(v___x_2448_);
v___x_2454_ = lean_box(0);
v_isShared_2455_ = v_isSharedCheck_2531_;
goto v_resetjp_2453_;
}
v_resetjp_2453_:
{
lean_object* v___x_2457_; 
if (v_isShared_2455_ == 0)
{
lean_ctor_set(v___x_2454_, 1, v___x_2427_);
v___x_2457_ = v___x_2454_;
goto v_reusejp_2456_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v_mctx_2449_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v___x_2427_);
lean_ctor_set(v_reuseFailAlloc_2530_, 2, v_zetaDeltaFVarIds_2450_);
lean_ctor_set(v_reuseFailAlloc_2530_, 3, v_postponed_2451_);
lean_ctor_set(v_reuseFailAlloc_2530_, 4, v_diag_2452_);
v___x_2457_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2456_;
}
v_reusejp_2456_:
{
lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v_env_2460_; lean_object* v_nextMacroScope_2461_; lean_object* v_ngen_2462_; lean_object* v_auxDeclNGen_2463_; lean_object* v_traceState_2464_; lean_object* v_recordedDeps_2465_; lean_object* v_messages_2466_; lean_object* v_infoState_2467_; lean_object* v_snapshotTasks_2468_; lean_object* v___x_2470_; uint8_t v_isShared_2471_; uint8_t v_isSharedCheck_2528_; 
v___x_2458_ = lean_st_ref_put(v_a_2365_, v___x_2457_);
v___x_2459_ = lean_st_ref_take(v_a_2367_);
v_env_2460_ = lean_ctor_get(v___x_2459_, 0);
v_nextMacroScope_2461_ = lean_ctor_get(v___x_2459_, 1);
v_ngen_2462_ = lean_ctor_get(v___x_2459_, 2);
v_auxDeclNGen_2463_ = lean_ctor_get(v___x_2459_, 3);
v_traceState_2464_ = lean_ctor_get(v___x_2459_, 4);
v_recordedDeps_2465_ = lean_ctor_get(v___x_2459_, 6);
v_messages_2466_ = lean_ctor_get(v___x_2459_, 7);
v_infoState_2467_ = lean_ctor_get(v___x_2459_, 8);
v_snapshotTasks_2468_ = lean_ctor_get(v___x_2459_, 9);
v_isSharedCheck_2528_ = !lean_is_exclusive(v___x_2459_);
if (v_isSharedCheck_2528_ == 0)
{
lean_object* v_unused_2529_; 
v_unused_2529_ = lean_ctor_get(v___x_2459_, 5);
lean_dec(v_unused_2529_);
v___x_2470_ = v___x_2459_;
v_isShared_2471_ = v_isSharedCheck_2528_;
goto v_resetjp_2469_;
}
else
{
lean_inc(v_snapshotTasks_2468_);
lean_inc(v_infoState_2467_);
lean_inc(v_messages_2466_);
lean_inc(v_recordedDeps_2465_);
lean_inc(v_traceState_2464_);
lean_inc(v_auxDeclNGen_2463_);
lean_inc(v_ngen_2462_);
lean_inc(v_nextMacroScope_2461_);
lean_inc(v_env_2460_);
lean_dec(v___x_2459_);
v___x_2470_ = lean_box(0);
v_isShared_2471_ = v_isSharedCheck_2528_;
goto v_resetjp_2469_;
}
v_resetjp_2469_:
{
lean_object* v___x_2472_; lean_object* v___x_2474_; 
lean_inc(v_declName_2362_);
v___x_2472_ = l_Lean_Meta_addToCompletionBlackList(v_env_2460_, v_declName_2362_);
if (v_isShared_2471_ == 0)
{
lean_ctor_set(v___x_2470_, 5, v___x_2415_);
lean_ctor_set(v___x_2470_, 0, v___x_2472_);
v___x_2474_ = v___x_2470_;
goto v_reusejp_2473_;
}
else
{
lean_object* v_reuseFailAlloc_2527_; 
v_reuseFailAlloc_2527_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2527_, 0, v___x_2472_);
lean_ctor_set(v_reuseFailAlloc_2527_, 1, v_nextMacroScope_2461_);
lean_ctor_set(v_reuseFailAlloc_2527_, 2, v_ngen_2462_);
lean_ctor_set(v_reuseFailAlloc_2527_, 3, v_auxDeclNGen_2463_);
lean_ctor_set(v_reuseFailAlloc_2527_, 4, v_traceState_2464_);
lean_ctor_set(v_reuseFailAlloc_2527_, 5, v___x_2415_);
lean_ctor_set(v_reuseFailAlloc_2527_, 6, v_recordedDeps_2465_);
lean_ctor_set(v_reuseFailAlloc_2527_, 7, v_messages_2466_);
lean_ctor_set(v_reuseFailAlloc_2527_, 8, v_infoState_2467_);
lean_ctor_set(v_reuseFailAlloc_2527_, 9, v_snapshotTasks_2468_);
v___x_2474_ = v_reuseFailAlloc_2527_;
goto v_reusejp_2473_;
}
v_reusejp_2473_:
{
lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v_mctx_2477_; lean_object* v_zetaDeltaFVarIds_2478_; lean_object* v_postponed_2479_; lean_object* v_diag_2480_; lean_object* v___x_2482_; uint8_t v_isShared_2483_; uint8_t v_isSharedCheck_2525_; 
v___x_2475_ = lean_st_ref_put(v_a_2367_, v___x_2474_);
v___x_2476_ = lean_st_ref_take(v_a_2365_);
v_mctx_2477_ = lean_ctor_get(v___x_2476_, 0);
v_zetaDeltaFVarIds_2478_ = lean_ctor_get(v___x_2476_, 2);
v_postponed_2479_ = lean_ctor_get(v___x_2476_, 3);
v_diag_2480_ = lean_ctor_get(v___x_2476_, 4);
v_isSharedCheck_2525_ = !lean_is_exclusive(v___x_2476_);
if (v_isSharedCheck_2525_ == 0)
{
lean_object* v_unused_2526_; 
v_unused_2526_ = lean_ctor_get(v___x_2476_, 1);
lean_dec(v_unused_2526_);
v___x_2482_ = v___x_2476_;
v_isShared_2483_ = v_isSharedCheck_2525_;
goto v_resetjp_2481_;
}
else
{
lean_inc(v_diag_2480_);
lean_inc(v_postponed_2479_);
lean_inc(v_zetaDeltaFVarIds_2478_);
lean_inc(v_mctx_2477_);
lean_dec(v___x_2476_);
v___x_2482_ = lean_box(0);
v_isShared_2483_ = v_isSharedCheck_2525_;
goto v_resetjp_2481_;
}
v_resetjp_2481_:
{
lean_object* v___x_2485_; 
if (v_isShared_2483_ == 0)
{
lean_ctor_set(v___x_2482_, 1, v___x_2427_);
v___x_2485_ = v___x_2482_;
goto v_reusejp_2484_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v_mctx_2477_);
lean_ctor_set(v_reuseFailAlloc_2524_, 1, v___x_2427_);
lean_ctor_set(v_reuseFailAlloc_2524_, 2, v_zetaDeltaFVarIds_2478_);
lean_ctor_set(v_reuseFailAlloc_2524_, 3, v_postponed_2479_);
lean_ctor_set(v_reuseFailAlloc_2524_, 4, v_diag_2480_);
v___x_2485_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2484_;
}
v_reusejp_2484_:
{
lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v_env_2488_; lean_object* v_nextMacroScope_2489_; lean_object* v_ngen_2490_; lean_object* v_auxDeclNGen_2491_; lean_object* v_traceState_2492_; lean_object* v_recordedDeps_2493_; lean_object* v_messages_2494_; lean_object* v_infoState_2495_; lean_object* v_snapshotTasks_2496_; lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2522_; 
v___x_2486_ = lean_st_ref_put(v_a_2365_, v___x_2485_);
v___x_2487_ = lean_st_ref_take(v_a_2367_);
v_env_2488_ = lean_ctor_get(v___x_2487_, 0);
v_nextMacroScope_2489_ = lean_ctor_get(v___x_2487_, 1);
v_ngen_2490_ = lean_ctor_get(v___x_2487_, 2);
v_auxDeclNGen_2491_ = lean_ctor_get(v___x_2487_, 3);
v_traceState_2492_ = lean_ctor_get(v___x_2487_, 4);
v_recordedDeps_2493_ = lean_ctor_get(v___x_2487_, 6);
v_messages_2494_ = lean_ctor_get(v___x_2487_, 7);
v_infoState_2495_ = lean_ctor_get(v___x_2487_, 8);
v_snapshotTasks_2496_ = lean_ctor_get(v___x_2487_, 9);
v_isSharedCheck_2522_ = !lean_is_exclusive(v___x_2487_);
if (v_isSharedCheck_2522_ == 0)
{
lean_object* v_unused_2523_; 
v_unused_2523_ = lean_ctor_get(v___x_2487_, 5);
lean_dec(v_unused_2523_);
v___x_2498_ = v___x_2487_;
v_isShared_2499_ = v_isSharedCheck_2522_;
goto v_resetjp_2497_;
}
else
{
lean_inc(v_snapshotTasks_2496_);
lean_inc(v_infoState_2495_);
lean_inc(v_messages_2494_);
lean_inc(v_recordedDeps_2493_);
lean_inc(v_traceState_2492_);
lean_inc(v_auxDeclNGen_2491_);
lean_inc(v_ngen_2490_);
lean_inc(v_nextMacroScope_2489_);
lean_inc(v_env_2488_);
lean_dec(v___x_2487_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2522_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v___x_2500_; lean_object* v___x_2502_; 
lean_inc(v_declName_2362_);
v___x_2500_ = l_Lean_addProtected(v_env_2488_, v_declName_2362_);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 5, v___x_2415_);
lean_ctor_set(v___x_2498_, 0, v___x_2500_);
v___x_2502_ = v___x_2498_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v___x_2500_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v_nextMacroScope_2489_);
lean_ctor_set(v_reuseFailAlloc_2521_, 2, v_ngen_2490_);
lean_ctor_set(v_reuseFailAlloc_2521_, 3, v_auxDeclNGen_2491_);
lean_ctor_set(v_reuseFailAlloc_2521_, 4, v_traceState_2492_);
lean_ctor_set(v_reuseFailAlloc_2521_, 5, v___x_2415_);
lean_ctor_set(v_reuseFailAlloc_2521_, 6, v_recordedDeps_2493_);
lean_ctor_set(v_reuseFailAlloc_2521_, 7, v_messages_2494_);
lean_ctor_set(v_reuseFailAlloc_2521_, 8, v_infoState_2495_);
lean_ctor_set(v_reuseFailAlloc_2521_, 9, v_snapshotTasks_2496_);
v___x_2502_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v_mctx_2505_; lean_object* v_zetaDeltaFVarIds_2506_; lean_object* v_postponed_2507_; lean_object* v_diag_2508_; lean_object* v___x_2510_; uint8_t v_isShared_2511_; uint8_t v_isSharedCheck_2519_; 
v___x_2503_ = lean_st_ref_put(v_a_2367_, v___x_2502_);
v___x_2504_ = lean_st_ref_take(v_a_2365_);
v_mctx_2505_ = lean_ctor_get(v___x_2504_, 0);
v_zetaDeltaFVarIds_2506_ = lean_ctor_get(v___x_2504_, 2);
v_postponed_2507_ = lean_ctor_get(v___x_2504_, 3);
v_diag_2508_ = lean_ctor_get(v___x_2504_, 4);
v_isSharedCheck_2519_ = !lean_is_exclusive(v___x_2504_);
if (v_isSharedCheck_2519_ == 0)
{
lean_object* v_unused_2520_; 
v_unused_2520_ = lean_ctor_get(v___x_2504_, 1);
lean_dec(v_unused_2520_);
v___x_2510_ = v___x_2504_;
v_isShared_2511_ = v_isSharedCheck_2519_;
goto v_resetjp_2509_;
}
else
{
lean_inc(v_diag_2508_);
lean_inc(v_postponed_2507_);
lean_inc(v_zetaDeltaFVarIds_2506_);
lean_inc(v_mctx_2505_);
lean_dec(v___x_2504_);
v___x_2510_ = lean_box(0);
v_isShared_2511_ = v_isSharedCheck_2519_;
goto v_resetjp_2509_;
}
v_resetjp_2509_:
{
lean_object* v___x_2513_; 
if (v_isShared_2511_ == 0)
{
lean_ctor_set(v___x_2510_, 1, v___x_2427_);
v___x_2513_ = v___x_2510_;
goto v_reusejp_2512_;
}
else
{
lean_object* v_reuseFailAlloc_2518_; 
v_reuseFailAlloc_2518_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2518_, 0, v_mctx_2505_);
lean_ctor_set(v_reuseFailAlloc_2518_, 1, v___x_2427_);
lean_ctor_set(v_reuseFailAlloc_2518_, 2, v_zetaDeltaFVarIds_2506_);
lean_ctor_set(v_reuseFailAlloc_2518_, 3, v_postponed_2507_);
lean_ctor_set(v_reuseFailAlloc_2518_, 4, v_diag_2508_);
v___x_2513_ = v_reuseFailAlloc_2518_;
goto v_reusejp_2512_;
}
v_reusejp_2512_:
{
lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; 
v___x_2514_ = lean_st_ref_put(v_a_2365_, v___x_2513_);
v___x_2515_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v_declName_2362_);
v___x_2516_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v___x_2515_, v_declName_2362_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
if (lean_obj_tag(v___x_2516_) == 0)
{
lean_object* v___x_2517_; 
lean_dec_ref_known(v___x_2516_, 1);
v___x_2517_ = l_Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15(v_declName_2362_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
return v___x_2517_;
}
else
{
lean_dec(v_declName_2362_);
return v___x_2516_;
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
lean_dec(v_declName_2362_);
return v___x_2400_;
}
}
}
else
{
lean_object* v_a_2544_; lean_object* v___x_2546_; uint8_t v_isShared_2547_; uint8_t v_isSharedCheck_2551_; 
lean_dec(v_levelParams_2379_);
lean_dec(v_declName_2362_);
v_a_2544_ = lean_ctor_get(v___x_2394_, 0);
v_isSharedCheck_2551_ = !lean_is_exclusive(v___x_2394_);
if (v_isSharedCheck_2551_ == 0)
{
v___x_2546_ = v___x_2394_;
v_isShared_2547_ = v_isSharedCheck_2551_;
goto v_resetjp_2545_;
}
else
{
lean_inc(v_a_2544_);
lean_dec(v___x_2394_);
v___x_2546_ = lean_box(0);
v_isShared_2547_ = v_isSharedCheck_2551_;
goto v_resetjp_2545_;
}
v_resetjp_2545_:
{
lean_object* v___x_2549_; 
if (v_isShared_2547_ == 0)
{
v___x_2549_ = v___x_2546_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v_a_2544_);
v___x_2549_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
return v___x_2549_;
}
}
}
}
}
}
else
{
lean_object* v_a_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2560_; 
lean_dec(v___x_2375_);
lean_del_object(v___x_2373_);
lean_dec_ref(v_val_2371_);
lean_dec(v_indName_2363_);
lean_dec(v_declName_2362_);
v_a_2553_ = lean_ctor_get(v___x_2376_, 0);
v_isSharedCheck_2560_ = !lean_is_exclusive(v___x_2376_);
if (v_isSharedCheck_2560_ == 0)
{
v___x_2555_ = v___x_2376_;
v_isShared_2556_ = v_isSharedCheck_2560_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_a_2553_);
lean_dec(v___x_2376_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2560_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2558_; 
if (v_isShared_2556_ == 0)
{
v___x_2558_ = v___x_2555_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v_a_2553_);
v___x_2558_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
return v___x_2558_;
}
}
}
}
}
else
{
lean_object* v___x_2562_; lean_object* v___x_2563_; 
lean_dec(v_a_2370_);
lean_dec(v_indName_2363_);
lean_dec(v_declName_2362_);
v___x_2562_ = lean_obj_once(&l_Lean_mkCasesOnSameCtorHet___closed__5, &l_Lean_mkCasesOnSameCtorHet___closed__5_once, _init_l_Lean_mkCasesOnSameCtorHet___closed__5);
v___x_2563_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3(v___x_2562_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
return v___x_2563_;
}
}
else
{
lean_object* v_a_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2571_; 
lean_dec(v_indName_2363_);
lean_dec(v_declName_2362_);
v_a_2564_ = lean_ctor_get(v___x_2369_, 0);
v_isSharedCheck_2571_ = !lean_is_exclusive(v___x_2369_);
if (v_isSharedCheck_2571_ == 0)
{
v___x_2566_ = v___x_2369_;
v_isShared_2567_ = v_isSharedCheck_2571_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_a_2564_);
lean_dec(v___x_2369_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2571_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
lean_object* v___x_2569_; 
if (v_isShared_2567_ == 0)
{
v___x_2569_ = v___x_2566_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2570_; 
v_reuseFailAlloc_2570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2570_, 0, v_a_2564_);
v___x_2569_ = v_reuseFailAlloc_2570_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
return v___x_2569_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtorHet___boxed(lean_object* v_declName_2572_, lean_object* v_indName_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_){
_start:
{
lean_object* v_res_2579_; 
v_res_2579_ = l_Lean_mkCasesOnSameCtorHet(v_declName_2572_, v_indName_2573_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_);
lean_dec(v_a_2577_);
lean_dec_ref(v_a_2576_);
lean_dec(v_a_2575_);
lean_dec_ref(v_a_2574_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5(lean_object* v_00_u03b1_2580_, lean_object* v_name_2581_, lean_object* v_type_2582_, lean_object* v_k_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_){
_start:
{
lean_object* v___x_2589_; 
v___x_2589_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v_name_2581_, v_type_2582_, v_k_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_);
return v___x_2589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___boxed(lean_object* v_00_u03b1_2590_, lean_object* v_name_2591_, lean_object* v_type_2592_, lean_object* v_k_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_){
_start:
{
lean_object* v_res_2599_; 
v_res_2599_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5(v_00_u03b1_2590_, v_name_2591_, v_type_2592_, v_k_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_);
lean_dec(v___y_2597_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2595_);
lean_dec_ref(v___y_2594_);
return v_res_2599_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(lean_object* v_tail_2600_, lean_object* v_params_2601_, lean_object* v_alts_2602_, lean_object* v___x_2603_, lean_object* v_ism2_2604_, lean_object* v_motive_2605_, lean_object* v_val_2606_, lean_object* v_indName_2607_, lean_object* v___x_2608_, lean_object* v___x_2609_, lean_object* v___x_2610_, lean_object* v_as_2611_, size_t v_sz_2612_, size_t v_i_2613_, lean_object* v_bs_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_){
_start:
{
lean_object* v___x_2620_; 
v___x_2620_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg(v_tail_2600_, v_params_2601_, v_alts_2602_, v___x_2603_, v_ism2_2604_, v_motive_2605_, v_val_2606_, v_indName_2607_, v___x_2608_, v___x_2609_, v___x_2610_, v_sz_2612_, v_i_2613_, v_bs_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_);
return v___x_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___boxed(lean_object** _args){
lean_object* v_tail_2621_ = _args[0];
lean_object* v_params_2622_ = _args[1];
lean_object* v_alts_2623_ = _args[2];
lean_object* v___x_2624_ = _args[3];
lean_object* v_ism2_2625_ = _args[4];
lean_object* v_motive_2626_ = _args[5];
lean_object* v_val_2627_ = _args[6];
lean_object* v_indName_2628_ = _args[7];
lean_object* v___x_2629_ = _args[8];
lean_object* v___x_2630_ = _args[9];
lean_object* v___x_2631_ = _args[10];
lean_object* v_as_2632_ = _args[11];
lean_object* v_sz_2633_ = _args[12];
lean_object* v_i_2634_ = _args[13];
lean_object* v_bs_2635_ = _args[14];
lean_object* v___y_2636_ = _args[15];
lean_object* v___y_2637_ = _args[16];
lean_object* v___y_2638_ = _args[17];
lean_object* v___y_2639_ = _args[18];
lean_object* v___y_2640_ = _args[19];
_start:
{
size_t v_sz_boxed_2641_; size_t v_i_boxed_2642_; lean_object* v_res_2643_; 
v_sz_boxed_2641_ = lean_unbox_usize(v_sz_2633_);
lean_dec(v_sz_2633_);
v_i_boxed_2642_ = lean_unbox_usize(v_i_2634_);
lean_dec(v_i_2634_);
v_res_2643_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6(v_tail_2621_, v_params_2622_, v_alts_2623_, v___x_2624_, v_ism2_2625_, v_motive_2626_, v_val_2627_, v_indName_2628_, v___x_2629_, v___x_2630_, v___x_2631_, v_as_2632_, v_sz_boxed_2641_, v_i_boxed_2642_, v_bs_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_);
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
lean_dec(v___y_2637_);
lean_dec_ref(v___y_2636_);
lean_dec_ref(v_as_2632_);
return v_res_2643_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7(lean_object* v_tail_2644_, lean_object* v_params_2645_, lean_object* v___x_2646_, lean_object* v_motive_2647_, lean_object* v_as_2648_, size_t v_sz_2649_, size_t v_i_2650_, lean_object* v_bs_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_){
_start:
{
lean_object* v___x_2657_; 
v___x_2657_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg(v_tail_2644_, v_params_2645_, v___x_2646_, v_motive_2647_, v_sz_2649_, v_i_2650_, v_bs_2651_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_);
return v___x_2657_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___boxed(lean_object* v_tail_2658_, lean_object* v_params_2659_, lean_object* v___x_2660_, lean_object* v_motive_2661_, lean_object* v_as_2662_, lean_object* v_sz_2663_, lean_object* v_i_2664_, lean_object* v_bs_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_){
_start:
{
size_t v_sz_boxed_2671_; size_t v_i_boxed_2672_; lean_object* v_res_2673_; 
v_sz_boxed_2671_ = lean_unbox_usize(v_sz_2663_);
lean_dec(v_sz_2663_);
v_i_boxed_2672_ = lean_unbox_usize(v_i_2664_);
lean_dec(v_i_2664_);
v_res_2673_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7(v_tail_2658_, v_params_2659_, v___x_2660_, v_motive_2661_, v_as_2662_, v_sz_boxed_2671_, v_i_boxed_2672_, v_bs_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_);
lean_dec(v___y_2669_);
lean_dec_ref(v___y_2668_);
lean_dec(v___y_2667_);
lean_dec_ref(v___y_2666_);
lean_dec_ref(v_as_2662_);
lean_dec_ref(v_params_2659_);
return v_res_2673_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12(lean_object* v_00_u03b1_2674_, lean_object* v_x_2675_, uint8_t v_isExporting_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_){
_start:
{
lean_object* v___x_2682_; 
v___x_2682_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(v_x_2675_, v_isExporting_2676_, v___y_2677_, v___y_2678_, v___y_2679_, v___y_2680_);
return v___x_2682_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___boxed(lean_object* v_00_u03b1_2683_, lean_object* v_x_2684_, lean_object* v_isExporting_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_, lean_object* v___y_2690_){
_start:
{
uint8_t v_isExporting_boxed_2691_; lean_object* v_res_2692_; 
v_isExporting_boxed_2691_ = lean_unbox(v_isExporting_2685_);
v_res_2692_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12(v_00_u03b1_2683_, v_x_2684_, v_isExporting_boxed_2691_, v___y_2686_, v___y_2687_, v___y_2688_, v___y_2689_);
lean_dec(v___y_2689_);
lean_dec_ref(v___y_2688_);
lean_dec(v___y_2687_);
lean_dec_ref(v___y_2686_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13_spec__16(lean_object* v_00_u03b2_2693_){
_start:
{
lean_object* v___x_2694_; 
v___x_2694_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2);
return v___x_2694_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg(){
_start:
{
lean_object* v___x_2696_; 
v___x_2696_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2);
return v___x_2696_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg___boxed(lean_object* v___dummy_2697_){
_start:
{
lean_object* v_res_2698_; 
v_res_2698_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13___redArg();
return v_res_2698_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_mkCasesOnSameCtorHet_spec__13(lean_object* v_00_u03b2_2699_){
_start:
{
lean_object* v___x_2700_; 
v___x_2700_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__2);
return v___x_2700_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(lean_object* v_00_u03b1_2701_, lean_object* v_constName_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_){
_start:
{
lean_object* v___x_2708_; 
v___x_2708_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___redArg(v_constName_2702_, v___y_2703_, v___y_2704_, v___y_2705_, v___y_2706_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2709_, lean_object* v_constName_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_){
_start:
{
lean_object* v_res_2716_; 
v_res_2716_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0(v_00_u03b1_2709_, v_constName_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_);
lean_dec(v___y_2714_);
lean_dec_ref(v___y_2713_);
lean_dec(v___y_2712_);
lean_dec_ref(v___y_2711_);
return v_res_2716_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(lean_object* v_00_u03b1_2717_, lean_object* v_attrName_2718_, lean_object* v_declName_2719_, lean_object* v_asyncPrefix_x3f_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
lean_object* v___x_2726_; 
v___x_2726_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___redArg(v_attrName_2718_, v_declName_2719_, v_asyncPrefix_x3f_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_);
return v___x_2726_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18___boxed(lean_object* v_00_u03b1_2727_, lean_object* v_attrName_2728_, lean_object* v_declName_2729_, lean_object* v_asyncPrefix_x3f_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_){
_start:
{
lean_object* v_res_2736_; 
v_res_2736_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18(v_00_u03b1_2727_, v_attrName_2728_, v_declName_2729_, v_asyncPrefix_x3f_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
lean_dec(v___y_2734_);
lean_dec_ref(v___y_2733_);
lean_dec(v___y_2732_);
lean_dec_ref(v___y_2731_);
return v_res_2736_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(lean_object* v_00_u03b1_2737_, lean_object* v_attrName_2738_, lean_object* v_declName_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_){
_start:
{
lean_object* v___x_2745_; 
v___x_2745_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___redArg(v_attrName_2738_, v_declName_2739_, v___y_2740_, v___y_2741_, v___y_2742_, v___y_2743_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19___boxed(lean_object* v_00_u03b1_2746_, lean_object* v_attrName_2747_, lean_object* v_declName_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__19(v_00_u03b1_2746_, v_attrName_2747_, v_declName_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_);
lean_dec(v___y_2752_);
lean_dec_ref(v___y_2751_);
lean_dec(v___y_2750_);
lean_dec_ref(v___y_2749_);
return v_res_2754_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(lean_object* v_declName_2755_, uint8_t v_s_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_){
_start:
{
lean_object* v___x_2762_; 
v___x_2762_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg(v_declName_2755_, v_s_2756_, v___y_2758_, v___y_2760_);
return v___x_2762_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___boxed(lean_object* v_declName_2763_, lean_object* v_s_2764_, lean_object* v___y_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_){
_start:
{
uint8_t v_s_boxed_2770_; lean_object* v_res_2771_; 
v_s_boxed_2770_ = lean_unbox(v_s_2764_);
v_res_2771_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21(v_declName_2763_, v_s_boxed_2770_, v___y_2765_, v___y_2766_, v___y_2767_, v___y_2768_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2767_);
lean_dec(v___y_2766_);
lean_dec_ref(v___y_2765_);
return v_res_2771_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6(lean_object* v_00_u03b1_2772_, lean_object* v_ref_2773_, lean_object* v_constName_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_){
_start:
{
lean_object* v___x_2780_; 
v___x_2780_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___redArg(v_ref_2773_, v_constName_2774_, v___y_2775_, v___y_2776_, v___y_2777_, v___y_2778_);
return v___x_2780_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6___boxed(lean_object* v_00_u03b1_2781_, lean_object* v_ref_2782_, lean_object* v_constName_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_){
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6(v_00_u03b1_2781_, v_ref_2782_, v_constName_2783_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_);
lean_dec(v___y_2787_);
lean_dec_ref(v___y_2786_);
lean_dec(v___y_2785_);
lean_dec_ref(v___y_2784_);
lean_dec(v_ref_2782_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22(lean_object* v_00_u03b1_2790_, lean_object* v_msg_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_){
_start:
{
lean_object* v___x_2797_; 
v___x_2797_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(v_msg_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___boxed(lean_object* v_00_u03b1_2798_, lean_object* v_msg_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_){
_start:
{
lean_object* v_res_2805_; 
v_res_2805_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22(v_00_u03b1_2798_, v_msg_2799_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_);
lean_dec(v___y_2803_);
lean_dec_ref(v___y_2802_);
lean_dec(v___y_2801_);
lean_dec_ref(v___y_2800_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18(lean_object* v_00_u03b1_2806_, lean_object* v_ref_2807_, lean_object* v_msg_2808_, lean_object* v_declHint_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_){
_start:
{
lean_object* v___x_2815_; 
v___x_2815_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___redArg(v_ref_2807_, v_msg_2808_, v_declHint_2809_, v___y_2810_, v___y_2811_, v___y_2812_, v___y_2813_);
return v___x_2815_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18___boxed(lean_object* v_00_u03b1_2816_, lean_object* v_ref_2817_, lean_object* v_msg_2818_, lean_object* v_declHint_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_){
_start:
{
lean_object* v_res_2825_; 
v_res_2825_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18(v_00_u03b1_2816_, v_ref_2817_, v_msg_2818_, v_declHint_2819_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_);
lean_dec(v___y_2823_);
lean_dec_ref(v___y_2822_);
lean_dec(v___y_2821_);
lean_dec_ref(v___y_2820_);
lean_dec(v_ref_2817_);
return v_res_2825_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29(lean_object* v_msg_2826_, lean_object* v_declHint_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_){
_start:
{
lean_object* v___x_2833_; 
v___x_2833_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___redArg(v_msg_2826_, v_declHint_2827_, v___y_2831_);
return v___x_2833_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29___boxed(lean_object* v_msg_2834_, lean_object* v_declHint_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_){
_start:
{
lean_object* v_res_2841_; 
v_res_2841_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__24_spec__29(v_msg_2834_, v_declHint_2835_, v___y_2836_, v___y_2837_, v___y_2838_, v___y_2839_);
lean_dec(v___y_2839_);
lean_dec_ref(v___y_2838_);
lean_dec(v___y_2837_);
lean_dec_ref(v___y_2836_);
return v_res_2841_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25(lean_object* v_00_u03b1_2842_, lean_object* v_ref_2843_, lean_object* v_msg_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_){
_start:
{
lean_object* v___x_2850_; 
v___x_2850_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___redArg(v_ref_2843_, v_msg_2844_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_);
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25___boxed(lean_object* v_00_u03b1_2851_, lean_object* v_ref_2852_, lean_object* v_msg_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_){
_start:
{
lean_object* v_res_2859_; 
v_res_2859_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0_spec__0_spec__6_spec__18_spec__25(v_00_u03b1_2851_, v_ref_2852_, v_msg_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_);
lean_dec(v___y_2857_);
lean_dec_ref(v___y_2856_);
lean_dec(v___y_2855_);
lean_dec_ref(v___y_2854_);
lean_dec(v_ref_2852_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(lean_object* v_e_2860_, lean_object* v___y_2861_){
_start:
{
uint8_t v___x_2863_; 
v___x_2863_ = l_Lean_Expr_hasMVar(v_e_2860_);
if (v___x_2863_ == 0)
{
lean_object* v___x_2864_; 
v___x_2864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2864_, 0, v_e_2860_);
return v___x_2864_;
}
else
{
lean_object* v___x_2865_; lean_object* v_mctx_2866_; lean_object* v___x_2867_; lean_object* v_fst_2868_; lean_object* v_snd_2869_; lean_object* v___x_2870_; lean_object* v_cache_2871_; lean_object* v_zetaDeltaFVarIds_2872_; lean_object* v_postponed_2873_; lean_object* v_diag_2874_; lean_object* v___x_2876_; uint8_t v_isShared_2877_; uint8_t v_isSharedCheck_2883_; 
v___x_2865_ = lean_st_ref_get(v___y_2861_);
v_mctx_2866_ = lean_ctor_get(v___x_2865_, 0);
lean_inc_ref(v_mctx_2866_);
lean_dec(v___x_2865_);
v___x_2867_ = l_Lean_instantiateMVarsCore(v_mctx_2866_, v_e_2860_);
v_fst_2868_ = lean_ctor_get(v___x_2867_, 0);
lean_inc(v_fst_2868_);
v_snd_2869_ = lean_ctor_get(v___x_2867_, 1);
lean_inc(v_snd_2869_);
lean_dec_ref(v___x_2867_);
v___x_2870_ = lean_st_ref_take(v___y_2861_);
v_cache_2871_ = lean_ctor_get(v___x_2870_, 1);
v_zetaDeltaFVarIds_2872_ = lean_ctor_get(v___x_2870_, 2);
v_postponed_2873_ = lean_ctor_get(v___x_2870_, 3);
v_diag_2874_ = lean_ctor_get(v___x_2870_, 4);
v_isSharedCheck_2883_ = !lean_is_exclusive(v___x_2870_);
if (v_isSharedCheck_2883_ == 0)
{
lean_object* v_unused_2884_; 
v_unused_2884_ = lean_ctor_get(v___x_2870_, 0);
lean_dec(v_unused_2884_);
v___x_2876_ = v___x_2870_;
v_isShared_2877_ = v_isSharedCheck_2883_;
goto v_resetjp_2875_;
}
else
{
lean_inc(v_diag_2874_);
lean_inc(v_postponed_2873_);
lean_inc(v_zetaDeltaFVarIds_2872_);
lean_inc(v_cache_2871_);
lean_dec(v___x_2870_);
v___x_2876_ = lean_box(0);
v_isShared_2877_ = v_isSharedCheck_2883_;
goto v_resetjp_2875_;
}
v_resetjp_2875_:
{
lean_object* v___x_2879_; 
if (v_isShared_2877_ == 0)
{
lean_ctor_set(v___x_2876_, 0, v_snd_2869_);
v___x_2879_ = v___x_2876_;
goto v_reusejp_2878_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_snd_2869_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v_cache_2871_);
lean_ctor_set(v_reuseFailAlloc_2882_, 2, v_zetaDeltaFVarIds_2872_);
lean_ctor_set(v_reuseFailAlloc_2882_, 3, v_postponed_2873_);
lean_ctor_set(v_reuseFailAlloc_2882_, 4, v_diag_2874_);
v___x_2879_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2878_;
}
v_reusejp_2878_:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2880_ = lean_st_ref_put(v___y_2861_, v___x_2879_);
v___x_2881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2881_, 0, v_fst_2868_);
return v___x_2881_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg___boxed(lean_object* v_e_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_){
_start:
{
lean_object* v_res_2888_; 
v_res_2888_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_e_2885_, v___y_2886_);
lean_dec(v___y_2886_);
return v_res_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(lean_object* v_e_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_){
_start:
{
lean_object* v___x_2895_; 
v___x_2895_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_e_2889_, v___y_2891_);
return v___x_2895_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___boxed(lean_object* v_e_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
lean_object* v_res_2902_; 
v_res_2902_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1(v_e_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
lean_dec(v___y_2900_);
lean_dec_ref(v___y_2899_);
lean_dec(v___y_2898_);
lean_dec_ref(v___y_2897_);
return v_res_2902_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0(lean_object* v_motive_2903_, lean_object* v___x_2904_, lean_object* v_newEqs1_2905_, uint8_t v___x_2906_, uint8_t v___x_2907_, uint8_t v___x_2908_, lean_object* v_ism1_x27_2909_, lean_object* v_ism2_x27_2910_, lean_object* v_newRefls1_2911_, lean_object* v_newEqs2_2912_, lean_object* v_newRefls2_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_){
_start:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2919_ = l_Lean_mkAppN(v_motive_2903_, v___x_2904_);
v___x_2920_ = l_Array_append___redArg(v_newEqs1_2905_, v_newEqs2_2912_);
v___x_2921_ = l_Lean_Meta_mkForallFVars(v___x_2920_, v___x_2919_, v___x_2906_, v___x_2907_, v___x_2907_, v___x_2908_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_);
lean_dec_ref(v___x_2920_);
if (lean_obj_tag(v___x_2921_) == 0)
{
lean_object* v_a_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v_a_2922_ = lean_ctor_get(v___x_2921_, 0);
lean_inc(v_a_2922_);
lean_dec_ref_known(v___x_2921_, 1);
v___x_2923_ = l_Array_append___redArg(v_ism1_x27_2909_, v_ism2_x27_2910_);
v___x_2924_ = l_Lean_Meta_mkLambdaFVars(v___x_2923_, v_a_2922_, v___x_2906_, v___x_2907_, v___x_2906_, v___x_2907_, v___x_2908_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_);
lean_dec_ref(v___x_2923_);
if (lean_obj_tag(v___x_2924_) == 0)
{
lean_object* v_a_2925_; lean_object* v___x_2927_; uint8_t v_isShared_2928_; uint8_t v_isSharedCheck_2934_; 
v_a_2925_ = lean_ctor_get(v___x_2924_, 0);
v_isSharedCheck_2934_ = !lean_is_exclusive(v___x_2924_);
if (v_isSharedCheck_2934_ == 0)
{
v___x_2927_ = v___x_2924_;
v_isShared_2928_ = v_isSharedCheck_2934_;
goto v_resetjp_2926_;
}
else
{
lean_inc(v_a_2925_);
lean_dec(v___x_2924_);
v___x_2927_ = lean_box(0);
v_isShared_2928_ = v_isSharedCheck_2934_;
goto v_resetjp_2926_;
}
v_resetjp_2926_:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2932_; 
v___x_2929_ = l_Array_append___redArg(v_newRefls1_2911_, v_newRefls2_2913_);
v___x_2930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2930_, 0, v_a_2925_);
lean_ctor_set(v___x_2930_, 1, v___x_2929_);
if (v_isShared_2928_ == 0)
{
lean_ctor_set(v___x_2927_, 0, v___x_2930_);
v___x_2932_ = v___x_2927_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v___x_2930_);
v___x_2932_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2931_;
}
v_reusejp_2931_:
{
return v___x_2932_;
}
}
}
else
{
lean_object* v_a_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_2942_; 
lean_dec_ref(v_newRefls1_2911_);
v_a_2935_ = lean_ctor_get(v___x_2924_, 0);
v_isSharedCheck_2942_ = !lean_is_exclusive(v___x_2924_);
if (v_isSharedCheck_2942_ == 0)
{
v___x_2937_ = v___x_2924_;
v_isShared_2938_ = v_isSharedCheck_2942_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_a_2935_);
lean_dec(v___x_2924_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_2942_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___x_2940_; 
if (v_isShared_2938_ == 0)
{
v___x_2940_ = v___x_2937_;
goto v_reusejp_2939_;
}
else
{
lean_object* v_reuseFailAlloc_2941_; 
v_reuseFailAlloc_2941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2941_, 0, v_a_2935_);
v___x_2940_ = v_reuseFailAlloc_2941_;
goto v_reusejp_2939_;
}
v_reusejp_2939_:
{
return v___x_2940_;
}
}
}
}
else
{
lean_object* v_a_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2950_; 
lean_dec_ref(v_newRefls1_2911_);
lean_dec_ref(v_ism1_x27_2909_);
v_a_2943_ = lean_ctor_get(v___x_2921_, 0);
v_isSharedCheck_2950_ = !lean_is_exclusive(v___x_2921_);
if (v_isSharedCheck_2950_ == 0)
{
v___x_2945_ = v___x_2921_;
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_a_2943_);
lean_dec(v___x_2921_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2950_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2948_; 
if (v_isShared_2946_ == 0)
{
v___x_2948_ = v___x_2945_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2949_; 
v_reuseFailAlloc_2949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2949_, 0, v_a_2943_);
v___x_2948_ = v_reuseFailAlloc_2949_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
return v___x_2948_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__0___boxed(lean_object* v_motive_2951_, lean_object* v___x_2952_, lean_object* v_newEqs1_2953_, lean_object* v___x_2954_, lean_object* v___x_2955_, lean_object* v___x_2956_, lean_object* v_ism1_x27_2957_, lean_object* v_ism2_x27_2958_, lean_object* v_newRefls1_2959_, lean_object* v_newEqs2_2960_, lean_object* v_newRefls2_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_){
_start:
{
uint8_t v___x_15037__boxed_2967_; uint8_t v___x_15038__boxed_2968_; uint8_t v___x_15039__boxed_2969_; lean_object* v_res_2970_; 
v___x_15037__boxed_2967_ = lean_unbox(v___x_2954_);
v___x_15038__boxed_2968_ = lean_unbox(v___x_2955_);
v___x_15039__boxed_2969_ = lean_unbox(v___x_2956_);
v_res_2970_ = l_Lean_mkCasesOnSameCtor___lam__0(v_motive_2951_, v___x_2952_, v_newEqs1_2953_, v___x_15037__boxed_2967_, v___x_15038__boxed_2968_, v___x_15039__boxed_2969_, v_ism1_x27_2957_, v_ism2_x27_2958_, v_newRefls1_2959_, v_newEqs2_2960_, v_newRefls2_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_);
lean_dec(v___y_2965_);
lean_dec_ref(v___y_2964_);
lean_dec(v___y_2963_);
lean_dec_ref(v___y_2962_);
lean_dec_ref(v_newRefls2_2961_);
lean_dec_ref(v_newEqs2_2960_);
lean_dec_ref(v_ism2_x27_2958_);
lean_dec_ref(v___x_2952_);
return v_res_2970_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1(lean_object* v_motive_2971_, lean_object* v___x_2972_, uint8_t v___x_2973_, uint8_t v___x_2974_, uint8_t v___x_2975_, lean_object* v_ism1_x27_2976_, lean_object* v_ism2_x27_2977_, lean_object* v_is_2978_, lean_object* v___x_2979_, lean_object* v_newEqs1_2980_, lean_object* v_newRefls1_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_){
_start:
{
lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___f_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; 
v___x_2987_ = lean_box(v___x_2973_);
v___x_2988_ = lean_box(v___x_2974_);
v___x_2989_ = lean_box(v___x_2975_);
lean_inc_ref(v_ism2_x27_2977_);
v___f_2990_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__0___boxed), 16, 9);
lean_closure_set(v___f_2990_, 0, v_motive_2971_);
lean_closure_set(v___f_2990_, 1, v___x_2972_);
lean_closure_set(v___f_2990_, 2, v_newEqs1_2980_);
lean_closure_set(v___f_2990_, 3, v___x_2987_);
lean_closure_set(v___f_2990_, 4, v___x_2988_);
lean_closure_set(v___f_2990_, 5, v___x_2989_);
lean_closure_set(v___f_2990_, 6, v_ism1_x27_2976_);
lean_closure_set(v___f_2990_, 7, v_ism2_x27_2977_);
lean_closure_set(v___f_2990_, 8, v_newRefls1_2981_);
v___x_2991_ = lean_array_push(v_is_2978_, v___x_2979_);
v___x_2992_ = l_Lean_Meta_withNewEqs___redArg(v___x_2991_, v_ism2_x27_2977_, v___f_2990_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_);
return v___x_2992_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__1___boxed(lean_object* v_motive_2993_, lean_object* v___x_2994_, lean_object* v___x_2995_, lean_object* v___x_2996_, lean_object* v___x_2997_, lean_object* v_ism1_x27_2998_, lean_object* v_ism2_x27_2999_, lean_object* v_is_3000_, lean_object* v___x_3001_, lean_object* v_newEqs1_3002_, lean_object* v_newRefls1_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_){
_start:
{
uint8_t v___x_15128__boxed_3009_; uint8_t v___x_15129__boxed_3010_; uint8_t v___x_15130__boxed_3011_; lean_object* v_res_3012_; 
v___x_15128__boxed_3009_ = lean_unbox(v___x_2995_);
v___x_15129__boxed_3010_ = lean_unbox(v___x_2996_);
v___x_15130__boxed_3011_ = lean_unbox(v___x_2997_);
v_res_3012_ = l_Lean_mkCasesOnSameCtor___lam__1(v_motive_2993_, v___x_2994_, v___x_15128__boxed_3009_, v___x_15129__boxed_3010_, v___x_15130__boxed_3011_, v_ism1_x27_2998_, v_ism2_x27_2999_, v_is_3000_, v___x_3001_, v_newEqs1_3002_, v_newRefls1_3003_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_);
lean_dec(v___y_3007_);
lean_dec_ref(v___y_3006_);
lean_dec(v___y_3005_);
lean_dec_ref(v___y_3004_);
return v_res_3012_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2(lean_object* v___x_3013_, uint8_t v___x_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_){
_start:
{
lean_object* v___x_3020_; 
v___x_3020_ = l_Lean_addDecl(v___x_3013_, v___x_3014_, v___y_3017_, v___y_3018_);
return v___x_3020_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__2___boxed(lean_object* v___x_3021_, lean_object* v___x_3022_, lean_object* v___y_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_){
_start:
{
uint8_t v___x_15170__boxed_3028_; lean_object* v_res_3029_; 
v___x_15170__boxed_3028_ = lean_unbox(v___x_3022_);
v_res_3029_ = l_Lean_mkCasesOnSameCtor___lam__2(v___x_3021_, v___x_15170__boxed_3028_, v___y_3023_, v___y_3024_, v___y_3025_, v___y_3026_);
lean_dec(v___y_3026_);
lean_dec_ref(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec_ref(v___y_3023_);
return v_res_3029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(lean_object* v_matcherName_3030_, lean_object* v_info_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_){
_start:
{
lean_object* v___x_3035_; lean_object* v_env_3036_; lean_object* v_nextMacroScope_3037_; lean_object* v_ngen_3038_; lean_object* v_auxDeclNGen_3039_; lean_object* v_traceState_3040_; lean_object* v_recordedDeps_3041_; lean_object* v_messages_3042_; lean_object* v_infoState_3043_; lean_object* v_snapshotTasks_3044_; lean_object* v___x_3046_; uint8_t v_isShared_3047_; uint8_t v_isSharedCheck_3071_; 
v___x_3035_ = lean_st_ref_take(v___y_3033_);
v_env_3036_ = lean_ctor_get(v___x_3035_, 0);
v_nextMacroScope_3037_ = lean_ctor_get(v___x_3035_, 1);
v_ngen_3038_ = lean_ctor_get(v___x_3035_, 2);
v_auxDeclNGen_3039_ = lean_ctor_get(v___x_3035_, 3);
v_traceState_3040_ = lean_ctor_get(v___x_3035_, 4);
v_recordedDeps_3041_ = lean_ctor_get(v___x_3035_, 6);
v_messages_3042_ = lean_ctor_get(v___x_3035_, 7);
v_infoState_3043_ = lean_ctor_get(v___x_3035_, 8);
v_snapshotTasks_3044_ = lean_ctor_get(v___x_3035_, 9);
v_isSharedCheck_3071_ = !lean_is_exclusive(v___x_3035_);
if (v_isSharedCheck_3071_ == 0)
{
lean_object* v_unused_3072_; 
v_unused_3072_ = lean_ctor_get(v___x_3035_, 5);
lean_dec(v_unused_3072_);
v___x_3046_ = v___x_3035_;
v_isShared_3047_ = v_isSharedCheck_3071_;
goto v_resetjp_3045_;
}
else
{
lean_inc(v_snapshotTasks_3044_);
lean_inc(v_infoState_3043_);
lean_inc(v_messages_3042_);
lean_inc(v_recordedDeps_3041_);
lean_inc(v_traceState_3040_);
lean_inc(v_auxDeclNGen_3039_);
lean_inc(v_ngen_3038_);
lean_inc(v_nextMacroScope_3037_);
lean_inc(v_env_3036_);
lean_dec(v___x_3035_);
v___x_3046_ = lean_box(0);
v_isShared_3047_ = v_isSharedCheck_3071_;
goto v_resetjp_3045_;
}
v_resetjp_3045_:
{
lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3051_; 
v___x_3048_ = l_Lean_Meta_Match_Extension_addMatcherInfo(v_env_3036_, v_matcherName_3030_, v_info_3031_);
v___x_3049_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__1);
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 5, v___x_3049_);
lean_ctor_set(v___x_3046_, 0, v___x_3048_);
v___x_3051_ = v___x_3046_;
goto v_reusejp_3050_;
}
else
{
lean_object* v_reuseFailAlloc_3070_; 
v_reuseFailAlloc_3070_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3070_, 0, v___x_3048_);
lean_ctor_set(v_reuseFailAlloc_3070_, 1, v_nextMacroScope_3037_);
lean_ctor_set(v_reuseFailAlloc_3070_, 2, v_ngen_3038_);
lean_ctor_set(v_reuseFailAlloc_3070_, 3, v_auxDeclNGen_3039_);
lean_ctor_set(v_reuseFailAlloc_3070_, 4, v_traceState_3040_);
lean_ctor_set(v_reuseFailAlloc_3070_, 5, v___x_3049_);
lean_ctor_set(v_reuseFailAlloc_3070_, 6, v_recordedDeps_3041_);
lean_ctor_set(v_reuseFailAlloc_3070_, 7, v_messages_3042_);
lean_ctor_set(v_reuseFailAlloc_3070_, 8, v_infoState_3043_);
lean_ctor_set(v_reuseFailAlloc_3070_, 9, v_snapshotTasks_3044_);
v___x_3051_ = v_reuseFailAlloc_3070_;
goto v_reusejp_3050_;
}
v_reusejp_3050_:
{
lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v_mctx_3054_; lean_object* v_zetaDeltaFVarIds_3055_; lean_object* v_postponed_3056_; lean_object* v_diag_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3068_; 
v___x_3052_ = lean_st_ref_put(v___y_3033_, v___x_3051_);
v___x_3053_ = lean_st_ref_take(v___y_3032_);
v_mctx_3054_ = lean_ctor_get(v___x_3053_, 0);
v_zetaDeltaFVarIds_3055_ = lean_ctor_get(v___x_3053_, 2);
v_postponed_3056_ = lean_ctor_get(v___x_3053_, 3);
v_diag_3057_ = lean_ctor_get(v___x_3053_, 4);
v_isSharedCheck_3068_ = !lean_is_exclusive(v___x_3053_);
if (v_isSharedCheck_3068_ == 0)
{
lean_object* v_unused_3069_; 
v_unused_3069_ = lean_ctor_get(v___x_3053_, 1);
lean_dec(v_unused_3069_);
v___x_3059_ = v___x_3053_;
v_isShared_3060_ = v_isSharedCheck_3068_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_diag_3057_);
lean_inc(v_postponed_3056_);
lean_inc(v_zetaDeltaFVarIds_3055_);
lean_inc(v_mctx_3054_);
lean_dec(v___x_3053_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3068_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3064_; 
v___x_3061_ = lean_box(0);
v___x_3062_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00Lean_mkCasesOnSameCtorHet_spec__15_spec__21___redArg___closed__5);
if (v_isShared_3060_ == 0)
{
lean_ctor_set(v___x_3059_, 1, v___x_3062_);
v___x_3064_ = v___x_3059_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_mctx_3054_);
lean_ctor_set(v_reuseFailAlloc_3067_, 1, v___x_3062_);
lean_ctor_set(v_reuseFailAlloc_3067_, 2, v_zetaDeltaFVarIds_3055_);
lean_ctor_set(v_reuseFailAlloc_3067_, 3, v_postponed_3056_);
lean_ctor_set(v_reuseFailAlloc_3067_, 4, v_diag_3057_);
v___x_3064_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
lean_object* v___x_3065_; lean_object* v___x_3066_; 
v___x_3065_ = lean_st_ref_put(v___y_3032_, v___x_3064_);
v___x_3066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3066_, 0, v___x_3061_);
return v___x_3066_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg___boxed(lean_object* v_matcherName_3073_, lean_object* v_info_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_){
_start:
{
lean_object* v_res_3078_; 
v_res_3078_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_matcherName_3073_, v_info_3074_, v___y_3075_, v___y_3076_);
lean_dec(v___y_3076_);
lean_dec(v___y_3075_);
return v_res_3078_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3080_; lean_object* v___x_3081_; 
v___x_3080_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__0));
v___x_3081_ = l_Lean_stringToMessageData(v___x_3080_);
return v___x_3081_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3083_; lean_object* v___x_3084_; 
v___x_3083_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__2));
v___x_3084_ = l_Lean_stringToMessageData(v___x_3083_);
return v___x_3084_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_3086_; lean_object* v___x_3087_; 
v___x_3086_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__4));
v___x_3087_ = l_Lean_stringToMessageData(v___x_3086_);
return v___x_3087_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9(void){
_start:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; 
v___x_3093_ = lean_box(0);
v___x_3094_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__8));
v___x_3095_ = l_Lean_mkConst(v___x_3094_, v___x_3093_);
return v___x_3095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(lean_object* v___x_3096_, lean_object* v_a_3097_, lean_object* v___x_3098_, lean_object* v_zs1_3099_, lean_object* v_snd_3100_, uint8_t v___x_3101_, uint8_t v___x_3102_, uint8_t v___x_3103_, lean_object* v_alts_3104_, lean_object* v_zs2_3105_, lean_object* v___ctorRet2_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_){
_start:
{
lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; 
v___x_3112_ = lean_array_get_borrowed(v___x_3096_, v_a_3097_, v___x_3098_);
lean_inc_ref(v_zs1_3099_);
v___x_3113_ = l_Array_append___redArg(v_zs1_3099_, v_zs2_3105_);
lean_inc(v___x_3112_);
v___x_3114_ = l_Lean_Meta_instantiateForall(v___x_3112_, v___x_3113_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
if (lean_obj_tag(v___x_3114_) == 0)
{
lean_object* v_a_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; 
v_a_3115_ = lean_ctor_get(v___x_3114_, 0);
lean_inc(v_a_3115_);
lean_dec_ref_known(v___x_3114_, 1);
v___x_3116_ = lean_box(0);
v___x_3117_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_3115_, v___x_3116_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
if (lean_obj_tag(v___x_3117_) == 0)
{
lean_object* v_a_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; 
v_a_3118_ = lean_ctor_get(v___x_3117_, 0);
lean_inc(v_a_3118_);
lean_dec_ref_known(v___x_3117_, 1);
v___x_3119_ = l_Lean_Expr_mvarId_x21(v_a_3118_);
v___x_3120_ = lean_array_get_size(v_snd_3100_);
v___x_3121_ = lean_box(0);
v___x_3122_ = lean_box(0);
lean_inc_ref(v___y_3109_);
v___x_3123_ = l_Lean_Meta_Cases_unifyEqs_x3f(v___x_3120_, v___x_3119_, v___x_3121_, v___x_3122_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
if (lean_obj_tag(v___x_3123_) == 0)
{
lean_object* v_a_3124_; 
v_a_3124_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_a_3124_);
lean_dec_ref_known(v___x_3123_, 1);
if (lean_obj_tag(v_a_3124_) == 0)
{
lean_object* v___x_3125_; lean_object* v___x_3126_; 
lean_dec(v_a_3118_);
lean_dec_ref(v___x_3113_);
lean_dec_ref(v_zs1_3099_);
v___x_3125_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__1);
v___x_3126_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(v___x_3125_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
return v___x_3126_;
}
else
{
lean_object* v_val_3127_; lean_object* v___x_3129_; uint8_t v_isShared_3130_; uint8_t v_isSharedCheck_3182_; 
v_val_3127_ = lean_ctor_get(v_a_3124_, 0);
v_isSharedCheck_3182_ = !lean_is_exclusive(v_a_3124_);
if (v_isSharedCheck_3182_ == 0)
{
v___x_3129_ = v_a_3124_;
v_isShared_3130_ = v_isSharedCheck_3182_;
goto v_resetjp_3128_;
}
else
{
lean_inc(v_val_3127_);
lean_dec(v_a_3124_);
v___x_3129_ = lean_box(0);
v_isShared_3130_ = v_isSharedCheck_3182_;
goto v_resetjp_3128_;
}
v_resetjp_3128_:
{
lean_object* v_fst_3131_; lean_object* v___x_3133_; uint8_t v_isShared_3134_; uint8_t v_isSharedCheck_3180_; 
v_fst_3131_ = lean_ctor_get(v_val_3127_, 0);
v_isSharedCheck_3180_ = !lean_is_exclusive(v_val_3127_);
if (v_isSharedCheck_3180_ == 0)
{
lean_object* v_unused_3181_; 
v_unused_3181_ = lean_ctor_get(v_val_3127_, 1);
lean_dec(v_unused_3181_);
v___x_3133_ = v_val_3127_;
v_isShared_3134_ = v_isSharedCheck_3180_;
goto v_resetjp_3132_;
}
else
{
lean_inc(v_fst_3131_);
lean_dec(v_val_3127_);
v___x_3133_ = lean_box(0);
v_isShared_3134_ = v_isSharedCheck_3180_;
goto v_resetjp_3132_;
}
v_resetjp_3132_:
{
lean_object* v___y_3136_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___x_3174_; uint8_t v___x_3175_; 
v___x_3172_ = lean_array_get_borrowed(v___x_3096_, v_alts_3104_, v___x_3098_);
v___x_3173_ = lean_array_get_size(v_zs1_3099_);
lean_dec_ref(v_zs1_3099_);
v___x_3174_ = lean_unsigned_to_nat(0u);
v___x_3175_ = lean_nat_dec_eq(v___x_3173_, v___x_3174_);
if (v___x_3175_ == 0)
{
lean_inc(v___x_3172_);
v___y_3136_ = v___x_3172_;
goto v___jp_3135_;
}
else
{
lean_object* v___x_3176_; uint8_t v___x_3177_; 
v___x_3176_ = lean_array_get_size(v_zs2_3105_);
v___x_3177_ = lean_nat_dec_eq(v___x_3176_, v___x_3174_);
if (v___x_3177_ == 0)
{
lean_inc(v___x_3172_);
v___y_3136_ = v___x_3172_;
goto v___jp_3135_;
}
else
{
lean_object* v___x_3178_; lean_object* v___x_3179_; 
v___x_3178_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__9);
lean_inc(v___x_3172_);
v___x_3179_ = l_Lean_Expr_app___override(v___x_3172_, v___x_3178_);
v___y_3136_ = v___x_3179_;
goto v___jp_3135_;
}
}
v___jp_3135_:
{
uint8_t v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; 
v___x_3137_ = 0;
v___x_3138_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3138_, 0, v___x_3137_);
lean_ctor_set_uint8(v___x_3138_, 1, v___x_3101_);
lean_ctor_set_uint8(v___x_3138_, 2, v___x_3102_);
lean_ctor_set_uint8(v___x_3138_, 3, v___x_3101_);
lean_inc_ref(v___y_3136_);
lean_inc(v_fst_3131_);
v___x_3139_ = l_Lean_MVarId_apply(v_fst_3131_, v___y_3136_, v___x_3138_, v___x_3122_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
if (lean_obj_tag(v___x_3139_) == 0)
{
lean_object* v_a_3140_; 
v_a_3140_ = lean_ctor_get(v___x_3139_, 0);
lean_inc(v_a_3140_);
lean_dec_ref_known(v___x_3139_, 1);
if (lean_obj_tag(v_a_3140_) == 0)
{
lean_object* v___x_3141_; 
lean_dec_ref(v___y_3136_);
lean_del_object(v___x_3133_);
lean_dec(v_fst_3131_);
lean_del_object(v___x_3129_);
v___x_3141_ = l_Lean_instantiateMVars___at___00Lean_mkCasesOnSameCtor_spec__1___redArg(v_a_3118_, v___y_3108_);
if (lean_obj_tag(v___x_3141_) == 0)
{
lean_object* v_a_3142_; lean_object* v___x_3143_; 
v_a_3142_ = lean_ctor_get(v___x_3141_, 0);
lean_inc(v_a_3142_);
lean_dec_ref_known(v___x_3141_, 1);
v___x_3143_ = l_Lean_Meta_mkLambdaFVars(v___x_3113_, v_a_3142_, v___x_3102_, v___x_3101_, v___x_3102_, v___x_3101_, v___x_3103_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
lean_dec_ref(v___x_3113_);
return v___x_3143_;
}
else
{
lean_dec_ref(v___x_3113_);
return v___x_3141_;
}
}
else
{
lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3161_; 
lean_dec(v_a_3118_);
lean_dec_ref(v___x_3113_);
v_isSharedCheck_3161_ = !lean_is_exclusive(v_a_3140_);
if (v_isSharedCheck_3161_ == 0)
{
lean_object* v_unused_3162_; lean_object* v_unused_3163_; 
v_unused_3162_ = lean_ctor_get(v_a_3140_, 1);
lean_dec(v_unused_3162_);
v_unused_3163_ = lean_ctor_get(v_a_3140_, 0);
lean_dec(v_unused_3163_);
v___x_3145_ = v_a_3140_;
v_isShared_3146_ = v_isSharedCheck_3161_;
goto v_resetjp_3144_;
}
else
{
lean_dec(v_a_3140_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3161_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v___x_3147_; lean_object* v___x_3148_; lean_object* v___x_3150_; 
v___x_3147_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__3);
v___x_3148_ = l_Lean_MessageData_ofExpr(v___y_3136_);
if (v_isShared_3146_ == 0)
{
lean_ctor_set_tag(v___x_3145_, 7);
lean_ctor_set(v___x_3145_, 1, v___x_3148_);
lean_ctor_set(v___x_3145_, 0, v___x_3147_);
v___x_3150_ = v___x_3145_;
goto v_reusejp_3149_;
}
else
{
lean_object* v_reuseFailAlloc_3160_; 
v_reuseFailAlloc_3160_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3160_, 0, v___x_3147_);
lean_ctor_set(v_reuseFailAlloc_3160_, 1, v___x_3148_);
v___x_3150_ = v_reuseFailAlloc_3160_;
goto v_reusejp_3149_;
}
v_reusejp_3149_:
{
lean_object* v___x_3151_; lean_object* v___x_3153_; 
v___x_3151_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___closed__5);
if (v_isShared_3134_ == 0)
{
lean_ctor_set_tag(v___x_3133_, 7);
lean_ctor_set(v___x_3133_, 1, v___x_3151_);
lean_ctor_set(v___x_3133_, 0, v___x_3150_);
v___x_3153_ = v___x_3133_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3159_; 
v_reuseFailAlloc_3159_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3159_, 0, v___x_3150_);
lean_ctor_set(v_reuseFailAlloc_3159_, 1, v___x_3151_);
v___x_3153_ = v_reuseFailAlloc_3159_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
lean_object* v___x_3155_; 
if (v_isShared_3130_ == 0)
{
lean_ctor_set(v___x_3129_, 0, v_fst_3131_);
v___x_3155_ = v___x_3129_;
goto v_reusejp_3154_;
}
else
{
lean_object* v_reuseFailAlloc_3158_; 
v_reuseFailAlloc_3158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3158_, 0, v_fst_3131_);
v___x_3155_ = v_reuseFailAlloc_3158_;
goto v_reusejp_3154_;
}
v_reusejp_3154_:
{
lean_object* v___x_3156_; lean_object* v___x_3157_; 
v___x_3156_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3156_, 0, v___x_3153_);
lean_ctor_set(v___x_3156_, 1, v___x_3155_);
v___x_3157_ = l_Lean_throwError___at___00Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14_spec__18_spec__22___redArg(v___x_3156_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_);
return v___x_3157_;
}
}
}
}
}
}
else
{
lean_object* v_a_3164_; lean_object* v___x_3166_; uint8_t v_isShared_3167_; uint8_t v_isSharedCheck_3171_; 
lean_dec_ref(v___y_3136_);
lean_del_object(v___x_3133_);
lean_dec(v_fst_3131_);
lean_del_object(v___x_3129_);
lean_dec(v_a_3118_);
lean_dec_ref(v___x_3113_);
v_a_3164_ = lean_ctor_get(v___x_3139_, 0);
v_isSharedCheck_3171_ = !lean_is_exclusive(v___x_3139_);
if (v_isSharedCheck_3171_ == 0)
{
v___x_3166_ = v___x_3139_;
v_isShared_3167_ = v_isSharedCheck_3171_;
goto v_resetjp_3165_;
}
else
{
lean_inc(v_a_3164_);
lean_dec(v___x_3139_);
v___x_3166_ = lean_box(0);
v_isShared_3167_ = v_isSharedCheck_3171_;
goto v_resetjp_3165_;
}
v_resetjp_3165_:
{
lean_object* v___x_3169_; 
if (v_isShared_3167_ == 0)
{
v___x_3169_ = v___x_3166_;
goto v_reusejp_3168_;
}
else
{
lean_object* v_reuseFailAlloc_3170_; 
v_reuseFailAlloc_3170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3170_, 0, v_a_3164_);
v___x_3169_ = v_reuseFailAlloc_3170_;
goto v_reusejp_3168_;
}
v_reusejp_3168_:
{
return v___x_3169_;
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
lean_object* v_a_3183_; lean_object* v___x_3185_; uint8_t v_isShared_3186_; uint8_t v_isSharedCheck_3190_; 
lean_dec(v_a_3118_);
lean_dec_ref(v___x_3113_);
lean_dec_ref(v_zs1_3099_);
v_a_3183_ = lean_ctor_get(v___x_3123_, 0);
v_isSharedCheck_3190_ = !lean_is_exclusive(v___x_3123_);
if (v_isSharedCheck_3190_ == 0)
{
v___x_3185_ = v___x_3123_;
v_isShared_3186_ = v_isSharedCheck_3190_;
goto v_resetjp_3184_;
}
else
{
lean_inc(v_a_3183_);
lean_dec(v___x_3123_);
v___x_3185_ = lean_box(0);
v_isShared_3186_ = v_isSharedCheck_3190_;
goto v_resetjp_3184_;
}
v_resetjp_3184_:
{
lean_object* v___x_3188_; 
if (v_isShared_3186_ == 0)
{
v___x_3188_ = v___x_3185_;
goto v_reusejp_3187_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v_a_3183_);
v___x_3188_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3187_;
}
v_reusejp_3187_:
{
return v___x_3188_;
}
}
}
}
else
{
lean_dec_ref(v___x_3113_);
lean_dec_ref(v_zs1_3099_);
return v___x_3117_;
}
}
else
{
lean_dec_ref(v___x_3113_);
lean_dec_ref(v_zs1_3099_);
return v___x_3114_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed(lean_object* v___x_3191_, lean_object* v_a_3192_, lean_object* v___x_3193_, lean_object* v_zs1_3194_, lean_object* v_snd_3195_, lean_object* v___x_3196_, lean_object* v___x_3197_, lean_object* v___x_3198_, lean_object* v_alts_3199_, lean_object* v_zs2_3200_, lean_object* v___ctorRet2_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_){
_start:
{
uint8_t v___x_15317__boxed_3207_; uint8_t v___x_15318__boxed_3208_; uint8_t v___x_15319__boxed_3209_; lean_object* v_res_3210_; 
v___x_15317__boxed_3207_ = lean_unbox(v___x_3196_);
v___x_15318__boxed_3208_ = lean_unbox(v___x_3197_);
v___x_15319__boxed_3209_ = lean_unbox(v___x_3198_);
v_res_3210_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0(v___x_3191_, v_a_3192_, v___x_3193_, v_zs1_3194_, v_snd_3195_, v___x_15317__boxed_3207_, v___x_15318__boxed_3208_, v___x_15319__boxed_3209_, v_alts_3199_, v_zs2_3200_, v___ctorRet2_3201_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_);
lean_dec(v___y_3205_);
lean_dec_ref(v___y_3204_);
lean_dec(v___y_3203_);
lean_dec_ref(v___y_3202_);
lean_dec_ref(v___ctorRet2_3201_);
lean_dec_ref(v_zs2_3200_);
lean_dec_ref(v_alts_3199_);
lean_dec_ref(v_snd_3195_);
lean_dec(v___x_3193_);
lean_dec_ref(v_a_3192_);
lean_dec_ref(v___x_3191_);
return v_res_3210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(lean_object* v___x_3211_, lean_object* v_a_3212_, lean_object* v___x_3213_, lean_object* v_snd_3214_, uint8_t v___x_3215_, uint8_t v___x_3216_, uint8_t v___x_3217_, lean_object* v_alts_3218_, lean_object* v_a_3219_, lean_object* v_zs1_3220_, lean_object* v___ctorRet1_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_){
_start:
{
lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; lean_object* v___f_3230_; lean_object* v___x_3231_; 
v___x_3227_ = lean_box(v___x_3215_);
v___x_3228_ = lean_box(v___x_3216_);
v___x_3229_ = lean_box(v___x_3217_);
v___f_3230_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__0___boxed), 16, 9);
lean_closure_set(v___f_3230_, 0, v___x_3211_);
lean_closure_set(v___f_3230_, 1, v_a_3212_);
lean_closure_set(v___f_3230_, 2, v___x_3213_);
lean_closure_set(v___f_3230_, 3, v_zs1_3220_);
lean_closure_set(v___f_3230_, 4, v_snd_3214_);
lean_closure_set(v___f_3230_, 5, v___x_3227_);
lean_closure_set(v___f_3230_, 6, v___x_3228_);
lean_closure_set(v___f_3230_, 7, v___x_3229_);
lean_closure_set(v___f_3230_, 8, v_alts_3218_);
v___x_3231_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_a_3219_, v___f_3230_, v___x_3216_, v___y_3222_, v___y_3223_, v___y_3224_, v___y_3225_);
return v___x_3231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed(lean_object* v___x_3232_, lean_object* v_a_3233_, lean_object* v___x_3234_, lean_object* v_snd_3235_, lean_object* v___x_3236_, lean_object* v___x_3237_, lean_object* v___x_3238_, lean_object* v_alts_3239_, lean_object* v_a_3240_, lean_object* v_zs1_3241_, lean_object* v___ctorRet1_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_){
_start:
{
uint8_t v___x_15534__boxed_3248_; uint8_t v___x_15535__boxed_3249_; uint8_t v___x_15536__boxed_3250_; lean_object* v_res_3251_; 
v___x_15534__boxed_3248_ = lean_unbox(v___x_3236_);
v___x_15535__boxed_3249_ = lean_unbox(v___x_3237_);
v___x_15536__boxed_3250_ = lean_unbox(v___x_3238_);
v_res_3251_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1(v___x_3232_, v_a_3233_, v___x_3234_, v_snd_3235_, v___x_15534__boxed_3248_, v___x_15535__boxed_3249_, v___x_15536__boxed_3250_, v_alts_3239_, v_a_3240_, v_zs1_3241_, v___ctorRet1_3242_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_);
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec_ref(v___y_3243_);
lean_dec_ref(v___ctorRet1_3242_);
return v_res_3251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(lean_object* v_tail_3252_, lean_object* v_params_3253_, lean_object* v_a_3254_, lean_object* v_snd_3255_, lean_object* v_alts_3256_, size_t v_sz_3257_, size_t v_i_3258_, lean_object* v_bs_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_){
_start:
{
uint8_t v___x_3265_; 
v___x_3265_ = lean_usize_dec_lt(v_i_3258_, v_sz_3257_);
if (v___x_3265_ == 0)
{
lean_object* v___x_3266_; 
lean_dec_ref(v_alts_3256_);
lean_dec_ref(v_snd_3255_);
lean_dec_ref(v_a_3254_);
lean_dec(v_tail_3252_);
v___x_3266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3266_, 0, v_bs_3259_);
return v___x_3266_;
}
else
{
lean_object* v___x_3267_; uint8_t v___x_3268_; uint8_t v___x_3269_; lean_object* v_v_3270_; lean_object* v___x_3271_; lean_object* v_bs_x27_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; 
v___x_3267_ = l_Lean_instInhabitedExpr;
v___x_3268_ = 0;
v___x_3269_ = 1;
v_v_3270_ = lean_array_uget(v_bs_3259_, v_i_3258_);
v___x_3271_ = lean_unsigned_to_nat(0u);
v_bs_x27_3272_ = lean_array_uset(v_bs_3259_, v_i_3258_, v___x_3271_);
v___x_3273_ = lean_usize_to_nat(v_i_3258_);
lean_inc(v_tail_3252_);
v___x_3274_ = l_Lean_mkConst(v_v_3270_, v_tail_3252_);
v___x_3275_ = l_Lean_mkAppN(v___x_3274_, v_params_3253_);
lean_inc(v___y_3263_);
lean_inc_ref(v___y_3262_);
lean_inc(v___y_3261_);
lean_inc_ref(v___y_3260_);
v___x_3276_ = lean_infer_type(v___x_3275_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_);
if (lean_obj_tag(v___x_3276_) == 0)
{
lean_object* v_a_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___f_3281_; lean_object* v___x_3282_; 
v_a_3277_ = lean_ctor_get(v___x_3276_, 0);
lean_inc_n(v_a_3277_, 2);
lean_dec_ref_known(v___x_3276_, 1);
v___x_3278_ = lean_box(v___x_3265_);
v___x_3279_ = lean_box(v___x_3268_);
v___x_3280_ = lean_box(v___x_3269_);
lean_inc_ref(v_alts_3256_);
lean_inc_ref(v_snd_3255_);
lean_inc_ref(v_a_3254_);
v___f_3281_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3281_, 0, v___x_3267_);
lean_closure_set(v___f_3281_, 1, v_a_3254_);
lean_closure_set(v___f_3281_, 2, v___x_3273_);
lean_closure_set(v___f_3281_, 3, v_snd_3255_);
lean_closure_set(v___f_3281_, 4, v___x_3278_);
lean_closure_set(v___f_3281_, 5, v___x_3279_);
lean_closure_set(v___f_3281_, 6, v___x_3280_);
lean_closure_set(v___f_3281_, 7, v_alts_3256_);
lean_closure_set(v___f_3281_, 8, v_a_3277_);
v___x_3282_ = l_Lean_Meta_forallTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__4___redArg(v_a_3277_, v___f_3281_, v___x_3268_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_);
if (lean_obj_tag(v___x_3282_) == 0)
{
lean_object* v_a_3283_; size_t v___x_3284_; size_t v___x_3285_; lean_object* v___x_3286_; 
v_a_3283_ = lean_ctor_get(v___x_3282_, 0);
lean_inc(v_a_3283_);
lean_dec_ref_known(v___x_3282_, 1);
v___x_3284_ = ((size_t)1ULL);
v___x_3285_ = lean_usize_add(v_i_3258_, v___x_3284_);
v___x_3286_ = lean_array_uset(v_bs_x27_3272_, v_i_3258_, v_a_3283_);
v_i_3258_ = v___x_3285_;
v_bs_3259_ = v___x_3286_;
goto _start;
}
else
{
lean_object* v_a_3288_; lean_object* v___x_3290_; uint8_t v_isShared_3291_; uint8_t v_isSharedCheck_3295_; 
lean_dec_ref(v_bs_x27_3272_);
lean_dec_ref(v_alts_3256_);
lean_dec_ref(v_snd_3255_);
lean_dec_ref(v_a_3254_);
lean_dec(v_tail_3252_);
v_a_3288_ = lean_ctor_get(v___x_3282_, 0);
v_isSharedCheck_3295_ = !lean_is_exclusive(v___x_3282_);
if (v_isSharedCheck_3295_ == 0)
{
v___x_3290_ = v___x_3282_;
v_isShared_3291_ = v_isSharedCheck_3295_;
goto v_resetjp_3289_;
}
else
{
lean_inc(v_a_3288_);
lean_dec(v___x_3282_);
v___x_3290_ = lean_box(0);
v_isShared_3291_ = v_isSharedCheck_3295_;
goto v_resetjp_3289_;
}
v_resetjp_3289_:
{
lean_object* v___x_3293_; 
if (v_isShared_3291_ == 0)
{
v___x_3293_ = v___x_3290_;
goto v_reusejp_3292_;
}
else
{
lean_object* v_reuseFailAlloc_3294_; 
v_reuseFailAlloc_3294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3294_, 0, v_a_3288_);
v___x_3293_ = v_reuseFailAlloc_3294_;
goto v_reusejp_3292_;
}
v_reusejp_3292_:
{
return v___x_3293_;
}
}
}
}
else
{
lean_object* v_a_3296_; lean_object* v___x_3298_; uint8_t v_isShared_3299_; uint8_t v_isSharedCheck_3303_; 
lean_dec(v___x_3273_);
lean_dec_ref(v_bs_x27_3272_);
lean_dec_ref(v_alts_3256_);
lean_dec_ref(v_snd_3255_);
lean_dec_ref(v_a_3254_);
lean_dec(v_tail_3252_);
v_a_3296_ = lean_ctor_get(v___x_3276_, 0);
v_isSharedCheck_3303_ = !lean_is_exclusive(v___x_3276_);
if (v_isSharedCheck_3303_ == 0)
{
v___x_3298_ = v___x_3276_;
v_isShared_3299_ = v_isSharedCheck_3303_;
goto v_resetjp_3297_;
}
else
{
lean_inc(v_a_3296_);
lean_dec(v___x_3276_);
v___x_3298_ = lean_box(0);
v_isShared_3299_ = v_isSharedCheck_3303_;
goto v_resetjp_3297_;
}
v_resetjp_3297_:
{
lean_object* v___x_3301_; 
if (v_isShared_3299_ == 0)
{
v___x_3301_ = v___x_3298_;
goto v_reusejp_3300_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v_a_3296_);
v___x_3301_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3300_;
}
v_reusejp_3300_:
{
return v___x_3301_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg___boxed(lean_object* v_tail_3304_, lean_object* v_params_3305_, lean_object* v_a_3306_, lean_object* v_snd_3307_, lean_object* v_alts_3308_, lean_object* v_sz_3309_, lean_object* v_i_3310_, lean_object* v_bs_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_){
_start:
{
size_t v_sz_boxed_3317_; size_t v_i_boxed_3318_; lean_object* v_res_3319_; 
v_sz_boxed_3317_ = lean_unbox_usize(v_sz_3309_);
lean_dec(v_sz_3309_);
v_i_boxed_3318_ = lean_unbox_usize(v_i_3310_);
lean_dec(v_i_3310_);
v_res_3319_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_3304_, v_params_3305_, v_a_3306_, v_snd_3307_, v_alts_3308_, v_sz_boxed_3317_, v_i_boxed_3318_, v_bs_3311_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_);
lean_dec(v___y_3315_);
lean_dec_ref(v___y_3314_);
lean_dec(v___y_3313_);
lean_dec_ref(v___y_3312_);
lean_dec_ref(v_params_3305_);
return v_res_3319_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___lam__3___closed__0(void){
_start:
{
lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; 
v___x_3320_ = lean_box(0);
v___x_3321_ = lean_unsigned_to_nat(16u);
v___x_3322_ = lean_mk_array(v___x_3321_, v___x_3320_);
return v___x_3322_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3(lean_object* v_motive_3323_, lean_object* v___x_3324_, uint8_t v___x_3325_, uint8_t v___x_3326_, uint8_t v___x_3327_, lean_object* v_ism1_x27_3328_, lean_object* v_is_3329_, lean_object* v___x_3330_, lean_object* v___x_3331_, lean_object* v___x_3332_, lean_object* v___x_3333_, lean_object* v_params_3334_, lean_object* v___x_3335_, lean_object* v___x_3336_, lean_object* v_heq_3337_, lean_object* v_val_3338_, lean_object* v_tail_3339_, lean_object* v_alts_3340_, size_t v_sz_3341_, size_t v___x_3342_, lean_object* v___x_3343_, lean_object* v___x_3344_, lean_object* v_declName_3345_, lean_object* v_levelParams_3346_, lean_object* v_numIndices_3347_, lean_object* v___x_3348_, lean_object* v___x_3349_, lean_object* v_numParams_3350_, lean_object* v_snd_3351_, lean_object* v_ism2_x27_3352_, lean_object* v_x_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_){
_start:
{
lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___f_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; 
v___x_3359_ = lean_box(v___x_3325_);
v___x_3360_ = lean_box(v___x_3326_);
v___x_3361_ = lean_box(v___x_3327_);
lean_inc_ref(v___x_3330_);
lean_inc_ref_n(v_is_3329_, 2);
lean_inc_ref(v_ism1_x27_3328_);
lean_inc_ref(v_motive_3323_);
v___f_3362_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__1___boxed), 16, 9);
lean_closure_set(v___f_3362_, 0, v_motive_3323_);
lean_closure_set(v___f_3362_, 1, v___x_3324_);
lean_closure_set(v___f_3362_, 2, v___x_3359_);
lean_closure_set(v___f_3362_, 3, v___x_3360_);
lean_closure_set(v___f_3362_, 4, v___x_3361_);
lean_closure_set(v___f_3362_, 5, v_ism1_x27_3328_);
lean_closure_set(v___f_3362_, 6, v_ism2_x27_3352_);
lean_closure_set(v___f_3362_, 7, v_is_3329_);
lean_closure_set(v___f_3362_, 8, v___x_3330_);
lean_inc_ref(v___x_3331_);
v___x_3363_ = lean_array_push(v_is_3329_, v___x_3331_);
v___x_3364_ = l_Lean_Meta_withNewEqs___redArg(v___x_3363_, v_ism1_x27_3328_, v___f_3362_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
if (lean_obj_tag(v___x_3364_) == 0)
{
lean_object* v_a_3365_; lean_object* v_fst_3366_; lean_object* v_snd_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3468_; 
v_a_3365_ = lean_ctor_get(v___x_3364_, 0);
lean_inc(v_a_3365_);
lean_dec_ref_known(v___x_3364_, 1);
v_fst_3366_ = lean_ctor_get(v_a_3365_, 0);
v_snd_3367_ = lean_ctor_get(v_a_3365_, 1);
v_isSharedCheck_3468_ = !lean_is_exclusive(v_a_3365_);
if (v_isSharedCheck_3468_ == 0)
{
v___x_3369_ = v_a_3365_;
v_isShared_3370_ = v_isSharedCheck_3468_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_snd_3367_);
lean_inc(v_fst_3366_);
lean_dec(v_a_3365_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3468_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; lean_object* v___x_3380_; 
v___x_3371_ = l_Lean_mkConst(v___x_3332_, v___x_3333_);
v___x_3372_ = l_Lean_mkAppN(v___x_3371_, v_params_3334_);
v___x_3373_ = l_Lean_Expr_app___override(v___x_3372_, v_fst_3366_);
lean_inc_ref(v_is_3329_);
v___x_3374_ = l_Array_append___redArg(v_is_3329_, v___x_3335_);
v___x_3375_ = l_Array_append___redArg(v___x_3374_, v_is_3329_);
v___x_3376_ = l_Array_append___redArg(v___x_3375_, v___x_3336_);
v___x_3377_ = l_Lean_mkAppN(v___x_3373_, v___x_3376_);
lean_dec_ref(v___x_3376_);
lean_inc_ref(v_heq_3337_);
v___x_3378_ = l_Lean_Expr_app___override(v___x_3377_, v_heq_3337_);
v___x_3379_ = l_Lean_InductiveVal_numCtors(v_val_3338_);
lean_inc_ref(v___x_3378_);
v___x_3380_ = l_Lean_Meta_inferArgumentTypesN(v___x_3379_, v___x_3378_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
if (lean_obj_tag(v___x_3380_) == 0)
{
lean_object* v_a_3381_; lean_object* v___x_3382_; 
v_a_3381_ = lean_ctor_get(v___x_3380_, 0);
lean_inc(v_a_3381_);
lean_dec_ref_known(v___x_3380_, 1);
lean_inc_ref(v_alts_3340_);
lean_inc(v_snd_3367_);
v___x_3382_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_3339_, v_params_3334_, v_a_3381_, v_snd_3367_, v_alts_3340_, v_sz_3341_, v___x_3342_, v___x_3343_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
if (lean_obj_tag(v___x_3382_) == 0)
{
lean_object* v_a_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; 
v_a_3383_ = lean_ctor_get(v___x_3382_, 0);
lean_inc(v_a_3383_);
lean_dec_ref_known(v___x_3382_, 1);
v___x_3384_ = l_Lean_mkAppN(v___x_3378_, v_a_3383_);
lean_dec(v_a_3383_);
v___x_3385_ = l_Lean_mkAppN(v___x_3384_, v_snd_3367_);
lean_dec(v_snd_3367_);
lean_inc_ref(v___x_3344_);
v___x_3386_ = lean_array_push(v___x_3344_, v_motive_3323_);
v___x_3387_ = l_Array_append___redArg(v_params_3334_, v___x_3386_);
lean_dec_ref(v___x_3386_);
v___x_3388_ = l_Array_append___redArg(v___x_3387_, v_is_3329_);
lean_dec_ref(v_is_3329_);
v___x_3389_ = lean_unsigned_to_nat(2u);
v___x_3390_ = lean_mk_empty_array_with_capacity(v___x_3389_);
v___x_3391_ = lean_array_push(v___x_3390_, v___x_3331_);
v___x_3392_ = lean_array_push(v___x_3391_, v___x_3330_);
v___x_3393_ = l_Array_append___redArg(v___x_3388_, v___x_3392_);
lean_dec_ref(v___x_3392_);
v___x_3394_ = lean_array_push(v___x_3344_, v_heq_3337_);
v___x_3395_ = l_Array_append___redArg(v___x_3393_, v___x_3394_);
lean_dec_ref(v___x_3394_);
v___x_3396_ = l_Array_append___redArg(v___x_3395_, v_alts_3340_);
lean_dec_ref(v_alts_3340_);
v___x_3397_ = l_Lean_Meta_mkLambdaFVars(v___x_3396_, v___x_3385_, v___x_3325_, v___x_3326_, v___x_3325_, v___x_3326_, v___x_3327_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
lean_dec_ref(v___x_3396_);
if (lean_obj_tag(v___x_3397_) == 0)
{
lean_object* v_a_3398_; lean_object* v___x_3399_; 
v_a_3398_ = lean_ctor_get(v___x_3397_, 0);
lean_inc_n(v_a_3398_, 2);
lean_dec_ref_known(v___x_3397_, 1);
lean_inc(v___y_3357_);
lean_inc_ref(v___y_3356_);
lean_inc(v___y_3355_);
lean_inc_ref(v___y_3354_);
v___x_3399_ = lean_infer_type(v_a_3398_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
if (lean_obj_tag(v___x_3399_) == 0)
{
lean_object* v_a_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v_a_3403_; lean_object* v___x_3405_; uint8_t v_isShared_3406_; uint8_t v_isSharedCheck_3435_; 
v_a_3400_ = lean_ctor_get(v___x_3399_, 0);
lean_inc(v_a_3400_);
lean_dec_ref_known(v___x_3399_, 1);
v___x_3401_ = lean_box(1);
lean_inc(v_declName_3345_);
v___x_3402_ = l_Lean_mkDefinitionValInferringUnsafe___at___00Lean_mkCasesOnSameCtorHet_spec__11___redArg(v_declName_3345_, v_levelParams_3346_, v_a_3400_, v_a_3398_, v___x_3401_, v___y_3357_);
v_a_3403_ = lean_ctor_get(v___x_3402_, 0);
v_isSharedCheck_3435_ = !lean_is_exclusive(v___x_3402_);
if (v_isSharedCheck_3435_ == 0)
{
v___x_3405_ = v___x_3402_;
v_isShared_3406_ = v_isSharedCheck_3435_;
goto v_resetjp_3404_;
}
else
{
lean_inc(v_a_3403_);
lean_dec(v___x_3402_);
v___x_3405_ = lean_box(0);
v_isShared_3406_ = v_isSharedCheck_3435_;
goto v_resetjp_3404_;
}
v_resetjp_3404_:
{
lean_object* v___x_3408_; 
if (v_isShared_3406_ == 0)
{
lean_ctor_set_tag(v___x_3405_, 1);
v___x_3408_ = v___x_3405_;
goto v_reusejp_3407_;
}
else
{
lean_object* v_reuseFailAlloc_3434_; 
v_reuseFailAlloc_3434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3434_, 0, v_a_3403_);
v___x_3408_ = v_reuseFailAlloc_3434_;
goto v_reusejp_3407_;
}
v_reusejp_3407_:
{
lean_object* v___x_3409_; lean_object* v___f_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3420_; 
v___x_3409_ = lean_box(v___x_3325_);
lean_inc_ref(v___x_3408_);
v___f_3410_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__2___boxed), 7, 2);
lean_closure_set(v___f_3410_, 0, v___x_3408_);
lean_closure_set(v___f_3410_, 1, v___x_3409_);
v___x_3411_ = lean_nat_add(v_numIndices_3347_, v___x_3348_);
lean_inc(v___x_3349_);
v___x_3412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3412_, 0, v___x_3349_);
v___x_3413_ = lean_box(0);
v___x_3414_ = lean_mk_empty_array_with_capacity(v___x_3348_);
v___x_3415_ = lean_array_push(v___x_3414_, v___x_3413_);
v___x_3416_ = lean_array_push(v___x_3415_, v___x_3413_);
v___x_3417_ = lean_array_push(v___x_3416_, v___x_3413_);
v___x_3418_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___lam__3___closed__0, &l_Lean_mkCasesOnSameCtor___lam__3___closed__0_once, _init_l_Lean_mkCasesOnSameCtor___lam__3___closed__0);
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 1, v___x_3418_);
lean_ctor_set(v___x_3369_, 0, v___x_3349_);
v___x_3420_ = v___x_3369_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v___x_3349_);
lean_ctor_set(v_reuseFailAlloc_3433_, 1, v___x_3418_);
v___x_3420_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
lean_object* v___x_3421_; uint8_t v___y_3423_; uint8_t v___x_3432_; 
v___x_3421_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3421_, 0, v_numParams_3350_);
lean_ctor_set(v___x_3421_, 1, v___x_3411_);
lean_ctor_set(v___x_3421_, 2, v_snd_3351_);
lean_ctor_set(v___x_3421_, 3, v___x_3412_);
lean_ctor_set(v___x_3421_, 4, v___x_3417_);
lean_ctor_set(v___x_3421_, 5, v___x_3420_);
v___x_3432_ = l_Lean_isPrivateName(v_declName_3345_);
if (v___x_3432_ == 0)
{
v___y_3423_ = v___x_3326_;
goto v___jp_3422_;
}
else
{
v___y_3423_ = v___x_3325_;
goto v___jp_3422_;
}
v___jp_3422_:
{
lean_object* v___x_3424_; 
v___x_3424_ = l_Lean_withExporting___at___00Lean_mkCasesOnSameCtorHet_spec__12___redArg(v___f_3410_, v___y_3423_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
if (lean_obj_tag(v___x_3424_) == 0)
{
lean_object* v___x_3425_; lean_object* v___x_3426_; 
lean_dec_ref_known(v___x_3424_, 1);
v___x_3425_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v_declName_3345_);
v___x_3426_ = l_Lean_TagAttribute_setTag___at___00Lean_mkCasesOnSameCtorHet_spec__14(v___x_3425_, v_declName_3345_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
if (lean_obj_tag(v___x_3426_) == 0)
{
lean_object* v___x_3427_; uint8_t v___x_3428_; lean_object* v___x_3429_; 
lean_dec_ref_known(v___x_3426_, 1);
lean_inc_n(v_declName_3345_, 2);
v___x_3427_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_declName_3345_, v___x_3421_, v___y_3355_, v___y_3357_);
lean_dec_ref(v___x_3427_);
v___x_3428_ = 0;
v___x_3429_ = l_Lean_Meta_setInlineAttribute(v_declName_3345_, v___x_3428_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
if (lean_obj_tag(v___x_3429_) == 0)
{
lean_object* v___x_3430_; 
lean_dec_ref_known(v___x_3429_, 1);
v___x_3430_ = l_Lean_enableRealizationsForConst(v_declName_3345_, v___y_3356_, v___y_3357_);
if (lean_obj_tag(v___x_3430_) == 0)
{
lean_object* v___x_3431_; 
lean_dec_ref_known(v___x_3430_, 1);
v___x_3431_ = l_Lean_compileDecl(v___x_3408_, v___x_3326_, v___y_3356_, v___y_3357_);
return v___x_3431_;
}
else
{
lean_dec_ref(v___x_3408_);
return v___x_3430_;
}
}
else
{
lean_dec_ref(v___x_3408_);
lean_dec(v_declName_3345_);
return v___x_3429_;
}
}
else
{
lean_dec_ref_known(v___x_3421_, 6);
lean_dec_ref(v___x_3408_);
lean_dec(v_declName_3345_);
return v___x_3426_;
}
}
else
{
lean_dec_ref_known(v___x_3421_, 6);
lean_dec_ref(v___x_3408_);
lean_dec(v_declName_3345_);
return v___x_3424_;
}
}
}
}
}
}
else
{
lean_object* v_a_3436_; lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3443_; 
lean_dec(v_a_3398_);
lean_del_object(v___x_3369_);
lean_dec_ref(v_snd_3351_);
lean_dec(v_numParams_3350_);
lean_dec(v___x_3349_);
lean_dec(v_levelParams_3346_);
lean_dec(v_declName_3345_);
v_a_3436_ = lean_ctor_get(v___x_3399_, 0);
v_isSharedCheck_3443_ = !lean_is_exclusive(v___x_3399_);
if (v_isSharedCheck_3443_ == 0)
{
v___x_3438_ = v___x_3399_;
v_isShared_3439_ = v_isSharedCheck_3443_;
goto v_resetjp_3437_;
}
else
{
lean_inc(v_a_3436_);
lean_dec(v___x_3399_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3443_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
lean_object* v___x_3441_; 
if (v_isShared_3439_ == 0)
{
v___x_3441_ = v___x_3438_;
goto v_reusejp_3440_;
}
else
{
lean_object* v_reuseFailAlloc_3442_; 
v_reuseFailAlloc_3442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3442_, 0, v_a_3436_);
v___x_3441_ = v_reuseFailAlloc_3442_;
goto v_reusejp_3440_;
}
v_reusejp_3440_:
{
return v___x_3441_;
}
}
}
}
else
{
lean_object* v_a_3444_; lean_object* v___x_3446_; uint8_t v_isShared_3447_; uint8_t v_isSharedCheck_3451_; 
lean_del_object(v___x_3369_);
lean_dec_ref(v_snd_3351_);
lean_dec(v_numParams_3350_);
lean_dec(v___x_3349_);
lean_dec(v_levelParams_3346_);
lean_dec(v_declName_3345_);
v_a_3444_ = lean_ctor_get(v___x_3397_, 0);
v_isSharedCheck_3451_ = !lean_is_exclusive(v___x_3397_);
if (v_isSharedCheck_3451_ == 0)
{
v___x_3446_ = v___x_3397_;
v_isShared_3447_ = v_isSharedCheck_3451_;
goto v_resetjp_3445_;
}
else
{
lean_inc(v_a_3444_);
lean_dec(v___x_3397_);
v___x_3446_ = lean_box(0);
v_isShared_3447_ = v_isSharedCheck_3451_;
goto v_resetjp_3445_;
}
v_resetjp_3445_:
{
lean_object* v___x_3449_; 
if (v_isShared_3447_ == 0)
{
v___x_3449_ = v___x_3446_;
goto v_reusejp_3448_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v_a_3444_);
v___x_3449_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3448_;
}
v_reusejp_3448_:
{
return v___x_3449_;
}
}
}
}
else
{
lean_object* v_a_3452_; lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3459_; 
lean_dec_ref(v___x_3378_);
lean_del_object(v___x_3369_);
lean_dec(v_snd_3367_);
lean_dec_ref(v_snd_3351_);
lean_dec(v_numParams_3350_);
lean_dec(v___x_3349_);
lean_dec(v_levelParams_3346_);
lean_dec(v_declName_3345_);
lean_dec_ref(v___x_3344_);
lean_dec_ref(v_alts_3340_);
lean_dec_ref(v_heq_3337_);
lean_dec_ref(v_params_3334_);
lean_dec_ref(v___x_3331_);
lean_dec_ref(v___x_3330_);
lean_dec_ref(v_is_3329_);
lean_dec_ref(v_motive_3323_);
v_a_3452_ = lean_ctor_get(v___x_3382_, 0);
v_isSharedCheck_3459_ = !lean_is_exclusive(v___x_3382_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3454_ = v___x_3382_;
v_isShared_3455_ = v_isSharedCheck_3459_;
goto v_resetjp_3453_;
}
else
{
lean_inc(v_a_3452_);
lean_dec(v___x_3382_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3459_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
lean_object* v___x_3457_; 
if (v_isShared_3455_ == 0)
{
v___x_3457_ = v___x_3454_;
goto v_reusejp_3456_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_a_3452_);
v___x_3457_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3456_;
}
v_reusejp_3456_:
{
return v___x_3457_;
}
}
}
}
else
{
lean_object* v_a_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3467_; 
lean_dec_ref(v___x_3378_);
lean_del_object(v___x_3369_);
lean_dec(v_snd_3367_);
lean_dec_ref(v_snd_3351_);
lean_dec(v_numParams_3350_);
lean_dec(v___x_3349_);
lean_dec(v_levelParams_3346_);
lean_dec(v_declName_3345_);
lean_dec_ref(v___x_3344_);
lean_dec_ref(v___x_3343_);
lean_dec_ref(v_alts_3340_);
lean_dec(v_tail_3339_);
lean_dec_ref(v_heq_3337_);
lean_dec_ref(v_params_3334_);
lean_dec_ref(v___x_3331_);
lean_dec_ref(v___x_3330_);
lean_dec_ref(v_is_3329_);
lean_dec_ref(v_motive_3323_);
v_a_3460_ = lean_ctor_get(v___x_3380_, 0);
v_isSharedCheck_3467_ = !lean_is_exclusive(v___x_3380_);
if (v_isSharedCheck_3467_ == 0)
{
v___x_3462_ = v___x_3380_;
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_a_3460_);
lean_dec(v___x_3380_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3467_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___x_3465_; 
if (v_isShared_3463_ == 0)
{
v___x_3465_ = v___x_3462_;
goto v_reusejp_3464_;
}
else
{
lean_object* v_reuseFailAlloc_3466_; 
v_reuseFailAlloc_3466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3466_, 0, v_a_3460_);
v___x_3465_ = v_reuseFailAlloc_3466_;
goto v_reusejp_3464_;
}
v_reusejp_3464_:
{
return v___x_3465_;
}
}
}
}
}
else
{
lean_object* v_a_3469_; lean_object* v___x_3471_; uint8_t v_isShared_3472_; uint8_t v_isSharedCheck_3476_; 
lean_dec_ref(v_snd_3351_);
lean_dec(v_numParams_3350_);
lean_dec(v___x_3349_);
lean_dec(v_levelParams_3346_);
lean_dec(v_declName_3345_);
lean_dec_ref(v___x_3344_);
lean_dec_ref(v___x_3343_);
lean_dec_ref(v_alts_3340_);
lean_dec(v_tail_3339_);
lean_dec_ref(v_heq_3337_);
lean_dec_ref(v_params_3334_);
lean_dec(v___x_3333_);
lean_dec(v___x_3332_);
lean_dec_ref(v___x_3331_);
lean_dec_ref(v___x_3330_);
lean_dec_ref(v_is_3329_);
lean_dec_ref(v_motive_3323_);
v_a_3469_ = lean_ctor_get(v___x_3364_, 0);
v_isSharedCheck_3476_ = !lean_is_exclusive(v___x_3364_);
if (v_isSharedCheck_3476_ == 0)
{
v___x_3471_ = v___x_3364_;
v_isShared_3472_ = v_isSharedCheck_3476_;
goto v_resetjp_3470_;
}
else
{
lean_inc(v_a_3469_);
lean_dec(v___x_3364_);
v___x_3471_ = lean_box(0);
v_isShared_3472_ = v_isSharedCheck_3476_;
goto v_resetjp_3470_;
}
v_resetjp_3470_:
{
lean_object* v___x_3474_; 
if (v_isShared_3472_ == 0)
{
v___x_3474_ = v___x_3471_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v_a_3469_);
v___x_3474_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3473_;
}
v_reusejp_3473_:
{
return v___x_3474_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__3___boxed(lean_object** _args){
lean_object* v_motive_3477_ = _args[0];
lean_object* v___x_3478_ = _args[1];
lean_object* v___x_3479_ = _args[2];
lean_object* v___x_3480_ = _args[3];
lean_object* v___x_3481_ = _args[4];
lean_object* v_ism1_x27_3482_ = _args[5];
lean_object* v_is_3483_ = _args[6];
lean_object* v___x_3484_ = _args[7];
lean_object* v___x_3485_ = _args[8];
lean_object* v___x_3486_ = _args[9];
lean_object* v___x_3487_ = _args[10];
lean_object* v_params_3488_ = _args[11];
lean_object* v___x_3489_ = _args[12];
lean_object* v___x_3490_ = _args[13];
lean_object* v_heq_3491_ = _args[14];
lean_object* v_val_3492_ = _args[15];
lean_object* v_tail_3493_ = _args[16];
lean_object* v_alts_3494_ = _args[17];
lean_object* v_sz_3495_ = _args[18];
lean_object* v___x_3496_ = _args[19];
lean_object* v___x_3497_ = _args[20];
lean_object* v___x_3498_ = _args[21];
lean_object* v_declName_3499_ = _args[22];
lean_object* v_levelParams_3500_ = _args[23];
lean_object* v_numIndices_3501_ = _args[24];
lean_object* v___x_3502_ = _args[25];
lean_object* v___x_3503_ = _args[26];
lean_object* v_numParams_3504_ = _args[27];
lean_object* v_snd_3505_ = _args[28];
lean_object* v_ism2_x27_3506_ = _args[29];
lean_object* v_x_3507_ = _args[30];
lean_object* v___y_3508_ = _args[31];
lean_object* v___y_3509_ = _args[32];
lean_object* v___y_3510_ = _args[33];
lean_object* v___y_3511_ = _args[34];
lean_object* v___y_3512_ = _args[35];
_start:
{
uint8_t v___x_15684__boxed_3513_; uint8_t v___x_15685__boxed_3514_; uint8_t v___x_15686__boxed_3515_; size_t v_sz_boxed_3516_; size_t v___x_15695__boxed_3517_; lean_object* v_res_3518_; 
v___x_15684__boxed_3513_ = lean_unbox(v___x_3479_);
v___x_15685__boxed_3514_ = lean_unbox(v___x_3480_);
v___x_15686__boxed_3515_ = lean_unbox(v___x_3481_);
v_sz_boxed_3516_ = lean_unbox_usize(v_sz_3495_);
lean_dec(v_sz_3495_);
v___x_15695__boxed_3517_ = lean_unbox_usize(v___x_3496_);
lean_dec(v___x_3496_);
v_res_3518_ = l_Lean_mkCasesOnSameCtor___lam__3(v_motive_3477_, v___x_3478_, v___x_15684__boxed_3513_, v___x_15685__boxed_3514_, v___x_15686__boxed_3515_, v_ism1_x27_3482_, v_is_3483_, v___x_3484_, v___x_3485_, v___x_3486_, v___x_3487_, v_params_3488_, v___x_3489_, v___x_3490_, v_heq_3491_, v_val_3492_, v_tail_3493_, v_alts_3494_, v_sz_boxed_3516_, v___x_15695__boxed_3517_, v___x_3497_, v___x_3498_, v_declName_3499_, v_levelParams_3500_, v_numIndices_3501_, v___x_3502_, v___x_3503_, v_numParams_3504_, v_snd_3505_, v_ism2_x27_3506_, v_x_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_);
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3510_);
lean_dec(v___y_3509_);
lean_dec_ref(v___y_3508_);
lean_dec_ref(v_x_3507_);
lean_dec(v___x_3502_);
lean_dec(v_numIndices_3501_);
lean_dec_ref(v_val_3492_);
lean_dec_ref(v___x_3490_);
lean_dec_ref(v___x_3489_);
return v_res_3518_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4(lean_object* v_motive_3519_, lean_object* v___x_3520_, uint8_t v___x_3521_, uint8_t v___x_3522_, uint8_t v___x_3523_, lean_object* v_is_3524_, lean_object* v___x_3525_, lean_object* v___x_3526_, lean_object* v___x_3527_, lean_object* v___x_3528_, lean_object* v_params_3529_, lean_object* v___x_3530_, lean_object* v___x_3531_, lean_object* v_heq_3532_, lean_object* v_val_3533_, lean_object* v_tail_3534_, lean_object* v_alts_3535_, size_t v_sz_3536_, size_t v___x_3537_, lean_object* v___x_3538_, lean_object* v___x_3539_, lean_object* v_declName_3540_, lean_object* v_levelParams_3541_, lean_object* v_numIndices_3542_, lean_object* v___x_3543_, lean_object* v___x_3544_, lean_object* v_numParams_3545_, lean_object* v_snd_3546_, lean_object* v___x_3547_, lean_object* v___x_3548_, lean_object* v_ism1_x27_3549_, lean_object* v_x_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_){
_start:
{
lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___f_3561_; lean_object* v___x_3562_; 
v___x_3556_ = lean_box(v___x_3521_);
v___x_3557_ = lean_box(v___x_3522_);
v___x_3558_ = lean_box(v___x_3523_);
v___x_3559_ = lean_box_usize(v_sz_3536_);
v___x_3560_ = lean_box_usize(v___x_3537_);
v___f_3561_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__3___boxed), 36, 29);
lean_closure_set(v___f_3561_, 0, v_motive_3519_);
lean_closure_set(v___f_3561_, 1, v___x_3520_);
lean_closure_set(v___f_3561_, 2, v___x_3556_);
lean_closure_set(v___f_3561_, 3, v___x_3557_);
lean_closure_set(v___f_3561_, 4, v___x_3558_);
lean_closure_set(v___f_3561_, 5, v_ism1_x27_3549_);
lean_closure_set(v___f_3561_, 6, v_is_3524_);
lean_closure_set(v___f_3561_, 7, v___x_3525_);
lean_closure_set(v___f_3561_, 8, v___x_3526_);
lean_closure_set(v___f_3561_, 9, v___x_3527_);
lean_closure_set(v___f_3561_, 10, v___x_3528_);
lean_closure_set(v___f_3561_, 11, v_params_3529_);
lean_closure_set(v___f_3561_, 12, v___x_3530_);
lean_closure_set(v___f_3561_, 13, v___x_3531_);
lean_closure_set(v___f_3561_, 14, v_heq_3532_);
lean_closure_set(v___f_3561_, 15, v_val_3533_);
lean_closure_set(v___f_3561_, 16, v_tail_3534_);
lean_closure_set(v___f_3561_, 17, v_alts_3535_);
lean_closure_set(v___f_3561_, 18, v___x_3559_);
lean_closure_set(v___f_3561_, 19, v___x_3560_);
lean_closure_set(v___f_3561_, 20, v___x_3538_);
lean_closure_set(v___f_3561_, 21, v___x_3539_);
lean_closure_set(v___f_3561_, 22, v_declName_3540_);
lean_closure_set(v___f_3561_, 23, v_levelParams_3541_);
lean_closure_set(v___f_3561_, 24, v_numIndices_3542_);
lean_closure_set(v___f_3561_, 25, v___x_3543_);
lean_closure_set(v___f_3561_, 26, v___x_3544_);
lean_closure_set(v___f_3561_, 27, v_numParams_3545_);
lean_closure_set(v___f_3561_, 28, v_snd_3546_);
v___x_3562_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v___x_3547_, v___x_3548_, v___f_3561_, v___x_3521_, v___x_3521_, v___y_3551_, v___y_3552_, v___y_3553_, v___y_3554_);
return v___x_3562_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__4___boxed(lean_object** _args){
lean_object* v_motive_3563_ = _args[0];
lean_object* v___x_3564_ = _args[1];
lean_object* v___x_3565_ = _args[2];
lean_object* v___x_3566_ = _args[3];
lean_object* v___x_3567_ = _args[4];
lean_object* v_is_3568_ = _args[5];
lean_object* v___x_3569_ = _args[6];
lean_object* v___x_3570_ = _args[7];
lean_object* v___x_3571_ = _args[8];
lean_object* v___x_3572_ = _args[9];
lean_object* v_params_3573_ = _args[10];
lean_object* v___x_3574_ = _args[11];
lean_object* v___x_3575_ = _args[12];
lean_object* v_heq_3576_ = _args[13];
lean_object* v_val_3577_ = _args[14];
lean_object* v_tail_3578_ = _args[15];
lean_object* v_alts_3579_ = _args[16];
lean_object* v_sz_3580_ = _args[17];
lean_object* v___x_3581_ = _args[18];
lean_object* v___x_3582_ = _args[19];
lean_object* v___x_3583_ = _args[20];
lean_object* v_declName_3584_ = _args[21];
lean_object* v_levelParams_3585_ = _args[22];
lean_object* v_numIndices_3586_ = _args[23];
lean_object* v___x_3587_ = _args[24];
lean_object* v___x_3588_ = _args[25];
lean_object* v_numParams_3589_ = _args[26];
lean_object* v_snd_3590_ = _args[27];
lean_object* v___x_3591_ = _args[28];
lean_object* v___x_3592_ = _args[29];
lean_object* v_ism1_x27_3593_ = _args[30];
lean_object* v_x_3594_ = _args[31];
lean_object* v___y_3595_ = _args[32];
lean_object* v___y_3596_ = _args[33];
lean_object* v___y_3597_ = _args[34];
lean_object* v___y_3598_ = _args[35];
lean_object* v___y_3599_ = _args[36];
_start:
{
uint8_t v___x_16006__boxed_3600_; uint8_t v___x_16007__boxed_3601_; uint8_t v___x_16008__boxed_3602_; size_t v_sz_boxed_3603_; size_t v___x_16017__boxed_3604_; lean_object* v_res_3605_; 
v___x_16006__boxed_3600_ = lean_unbox(v___x_3565_);
v___x_16007__boxed_3601_ = lean_unbox(v___x_3566_);
v___x_16008__boxed_3602_ = lean_unbox(v___x_3567_);
v_sz_boxed_3603_ = lean_unbox_usize(v_sz_3580_);
lean_dec(v_sz_3580_);
v___x_16017__boxed_3604_ = lean_unbox_usize(v___x_3581_);
lean_dec(v___x_3581_);
v_res_3605_ = l_Lean_mkCasesOnSameCtor___lam__4(v_motive_3563_, v___x_3564_, v___x_16006__boxed_3600_, v___x_16007__boxed_3601_, v___x_16008__boxed_3602_, v_is_3568_, v___x_3569_, v___x_3570_, v___x_3571_, v___x_3572_, v_params_3573_, v___x_3574_, v___x_3575_, v_heq_3576_, v_val_3577_, v_tail_3578_, v_alts_3579_, v_sz_boxed_3603_, v___x_16017__boxed_3604_, v___x_3582_, v___x_3583_, v_declName_3584_, v_levelParams_3585_, v_numIndices_3586_, v___x_3587_, v___x_3588_, v_numParams_3589_, v_snd_3590_, v___x_3591_, v___x_3592_, v_ism1_x27_3593_, v_x_3594_, v___y_3595_, v___y_3596_, v___y_3597_, v___y_3598_);
lean_dec(v___y_3598_);
lean_dec_ref(v___y_3597_);
lean_dec(v___y_3596_);
lean_dec_ref(v___y_3595_);
lean_dec_ref(v_x_3594_);
return v_res_3605_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5(lean_object* v_numIndices_3606_, lean_object* v___x_3607_, lean_object* v_motive_3608_, lean_object* v___x_3609_, uint8_t v___x_3610_, uint8_t v___x_3611_, uint8_t v___x_3612_, lean_object* v_is_3613_, lean_object* v___x_3614_, lean_object* v___x_3615_, lean_object* v___x_3616_, lean_object* v___x_3617_, lean_object* v_params_3618_, lean_object* v___x_3619_, lean_object* v___x_3620_, lean_object* v_heq_3621_, lean_object* v_val_3622_, lean_object* v_tail_3623_, size_t v_sz_3624_, size_t v___x_3625_, lean_object* v___x_3626_, lean_object* v___x_3627_, lean_object* v_declName_3628_, lean_object* v_levelParams_3629_, lean_object* v___x_3630_, lean_object* v___x_3631_, lean_object* v_numParams_3632_, lean_object* v_snd_3633_, lean_object* v___x_3634_, lean_object* v_alts_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_){
_start:
{
lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___f_3648_; lean_object* v___x_3649_; 
v___x_3641_ = lean_nat_add(v_numIndices_3606_, v___x_3607_);
v___x_3642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3642_, 0, v___x_3641_);
v___x_3643_ = lean_box(v___x_3610_);
v___x_3644_ = lean_box(v___x_3611_);
v___x_3645_ = lean_box(v___x_3612_);
v___x_3646_ = lean_box_usize(v_sz_3624_);
v___x_3647_ = lean_box_usize(v___x_3625_);
lean_inc_ref(v___x_3642_);
lean_inc_ref(v___x_3634_);
v___f_3648_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__4___boxed), 37, 30);
lean_closure_set(v___f_3648_, 0, v_motive_3608_);
lean_closure_set(v___f_3648_, 1, v___x_3609_);
lean_closure_set(v___f_3648_, 2, v___x_3643_);
lean_closure_set(v___f_3648_, 3, v___x_3644_);
lean_closure_set(v___f_3648_, 4, v___x_3645_);
lean_closure_set(v___f_3648_, 5, v_is_3613_);
lean_closure_set(v___f_3648_, 6, v___x_3614_);
lean_closure_set(v___f_3648_, 7, v___x_3615_);
lean_closure_set(v___f_3648_, 8, v___x_3616_);
lean_closure_set(v___f_3648_, 9, v___x_3617_);
lean_closure_set(v___f_3648_, 10, v_params_3618_);
lean_closure_set(v___f_3648_, 11, v___x_3619_);
lean_closure_set(v___f_3648_, 12, v___x_3620_);
lean_closure_set(v___f_3648_, 13, v_heq_3621_);
lean_closure_set(v___f_3648_, 14, v_val_3622_);
lean_closure_set(v___f_3648_, 15, v_tail_3623_);
lean_closure_set(v___f_3648_, 16, v_alts_3635_);
lean_closure_set(v___f_3648_, 17, v___x_3646_);
lean_closure_set(v___f_3648_, 18, v___x_3647_);
lean_closure_set(v___f_3648_, 19, v___x_3626_);
lean_closure_set(v___f_3648_, 20, v___x_3627_);
lean_closure_set(v___f_3648_, 21, v_declName_3628_);
lean_closure_set(v___f_3648_, 22, v_levelParams_3629_);
lean_closure_set(v___f_3648_, 23, v_numIndices_3606_);
lean_closure_set(v___f_3648_, 24, v___x_3630_);
lean_closure_set(v___f_3648_, 25, v___x_3631_);
lean_closure_set(v___f_3648_, 26, v_numParams_3632_);
lean_closure_set(v___f_3648_, 27, v_snd_3633_);
lean_closure_set(v___f_3648_, 28, v___x_3634_);
lean_closure_set(v___f_3648_, 29, v___x_3642_);
v___x_3649_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v___x_3634_, v___x_3642_, v___f_3648_, v___x_3610_, v___x_3610_, v___y_3636_, v___y_3637_, v___y_3638_, v___y_3639_);
return v___x_3649_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__5___boxed(lean_object** _args){
lean_object* v_numIndices_3650_ = _args[0];
lean_object* v___x_3651_ = _args[1];
lean_object* v_motive_3652_ = _args[2];
lean_object* v___x_3653_ = _args[3];
lean_object* v___x_3654_ = _args[4];
lean_object* v___x_3655_ = _args[5];
lean_object* v___x_3656_ = _args[6];
lean_object* v_is_3657_ = _args[7];
lean_object* v___x_3658_ = _args[8];
lean_object* v___x_3659_ = _args[9];
lean_object* v___x_3660_ = _args[10];
lean_object* v___x_3661_ = _args[11];
lean_object* v_params_3662_ = _args[12];
lean_object* v___x_3663_ = _args[13];
lean_object* v___x_3664_ = _args[14];
lean_object* v_heq_3665_ = _args[15];
lean_object* v_val_3666_ = _args[16];
lean_object* v_tail_3667_ = _args[17];
lean_object* v_sz_3668_ = _args[18];
lean_object* v___x_3669_ = _args[19];
lean_object* v___x_3670_ = _args[20];
lean_object* v___x_3671_ = _args[21];
lean_object* v_declName_3672_ = _args[22];
lean_object* v_levelParams_3673_ = _args[23];
lean_object* v___x_3674_ = _args[24];
lean_object* v___x_3675_ = _args[25];
lean_object* v_numParams_3676_ = _args[26];
lean_object* v_snd_3677_ = _args[27];
lean_object* v___x_3678_ = _args[28];
lean_object* v_alts_3679_ = _args[29];
lean_object* v___y_3680_ = _args[30];
lean_object* v___y_3681_ = _args[31];
lean_object* v___y_3682_ = _args[32];
lean_object* v___y_3683_ = _args[33];
lean_object* v___y_3684_ = _args[34];
_start:
{
uint8_t v___x_16099__boxed_3685_; uint8_t v___x_16100__boxed_3686_; uint8_t v___x_16101__boxed_3687_; size_t v_sz_boxed_3688_; size_t v___x_16110__boxed_3689_; lean_object* v_res_3690_; 
v___x_16099__boxed_3685_ = lean_unbox(v___x_3654_);
v___x_16100__boxed_3686_ = lean_unbox(v___x_3655_);
v___x_16101__boxed_3687_ = lean_unbox(v___x_3656_);
v_sz_boxed_3688_ = lean_unbox_usize(v_sz_3668_);
lean_dec(v_sz_3668_);
v___x_16110__boxed_3689_ = lean_unbox_usize(v___x_3669_);
lean_dec(v___x_3669_);
v_res_3690_ = l_Lean_mkCasesOnSameCtor___lam__5(v_numIndices_3650_, v___x_3651_, v_motive_3652_, v___x_3653_, v___x_16099__boxed_3685_, v___x_16100__boxed_3686_, v___x_16101__boxed_3687_, v_is_3657_, v___x_3658_, v___x_3659_, v___x_3660_, v___x_3661_, v_params_3662_, v___x_3663_, v___x_3664_, v_heq_3665_, v_val_3666_, v_tail_3667_, v_sz_boxed_3688_, v___x_16110__boxed_3689_, v___x_3670_, v___x_3671_, v_declName_3672_, v_levelParams_3673_, v___x_3674_, v___x_3675_, v_numParams_3676_, v_snd_3677_, v___x_3678_, v_alts_3679_, v___y_3680_, v___y_3681_, v___y_3682_, v___y_3683_);
lean_dec(v___y_3683_);
lean_dec_ref(v___y_3682_);
lean_dec(v___y_3681_);
lean_dec_ref(v___y_3680_);
lean_dec(v___x_3651_);
return v_res_3690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed(lean_object* v_acc_3691_, lean_object* v_declInfos_3692_, lean_object* v_k_3693_, lean_object* v_kind_3694_, lean_object* v_x_3695_, lean_object* v___y_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_){
_start:
{
uint8_t v_kind_boxed_3701_; lean_object* v_res_3702_; 
v_kind_boxed_3701_ = lean_unbox(v_kind_3694_);
v_res_3702_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(v_acc_3691_, v_declInfos_3692_, v_k_3693_, v_kind_boxed_3701_, v_x_3695_, v___y_3696_, v___y_3697_, v___y_3698_, v___y_3699_);
lean_dec(v___y_3699_);
lean_dec_ref(v___y_3698_);
lean_dec(v___y_3697_);
lean_dec_ref(v___y_3696_);
return v_res_3702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(lean_object* v_declInfos_3703_, lean_object* v_k_3704_, uint8_t v_kind_3705_, lean_object* v_acc_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_, lean_object* v___y_3709_, lean_object* v___y_3710_){
_start:
{
lean_object* v___x_3712_; lean_object* v_toApplicative_3713_; lean_object* v_toFunctor_3714_; lean_object* v_toSeq_3715_; lean_object* v_toSeqLeft_3716_; lean_object* v_toSeqRight_3717_; lean_object* v___f_3718_; lean_object* v___f_3719_; lean_object* v___f_3720_; lean_object* v___f_3721_; lean_object* v___x_3722_; lean_object* v___f_3723_; lean_object* v___f_3724_; lean_object* v___f_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v_toApplicative_3729_; lean_object* v___x_3731_; uint8_t v_isShared_3732_; uint8_t v_isSharedCheck_3787_; 
v___x_3712_ = lean_obj_once(&l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1, &l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1_once, _init_l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__1);
v_toApplicative_3713_ = lean_ctor_get(v___x_3712_, 0);
v_toFunctor_3714_ = lean_ctor_get(v_toApplicative_3713_, 0);
v_toSeq_3715_ = lean_ctor_get(v_toApplicative_3713_, 2);
v_toSeqLeft_3716_ = lean_ctor_get(v_toApplicative_3713_, 3);
v_toSeqRight_3717_ = lean_ctor_get(v_toApplicative_3713_, 4);
v___f_3718_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__2));
v___f_3719_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__3));
lean_inc_ref_n(v_toFunctor_3714_, 2);
v___f_3720_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3720_, 0, v_toFunctor_3714_);
v___f_3721_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3721_, 0, v_toFunctor_3714_);
v___x_3722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3722_, 0, v___f_3720_);
lean_ctor_set(v___x_3722_, 1, v___f_3721_);
lean_inc(v_toSeqRight_3717_);
v___f_3723_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3723_, 0, v_toSeqRight_3717_);
lean_inc(v_toSeqLeft_3716_);
v___f_3724_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3724_, 0, v_toSeqLeft_3716_);
lean_inc(v_toSeq_3715_);
v___f_3725_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3725_, 0, v_toSeq_3715_);
v___x_3726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3726_, 0, v___x_3722_);
lean_ctor_set(v___x_3726_, 1, v___f_3718_);
lean_ctor_set(v___x_3726_, 2, v___f_3725_);
lean_ctor_set(v___x_3726_, 3, v___f_3724_);
lean_ctor_set(v___x_3726_, 4, v___f_3723_);
v___x_3727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3727_, 0, v___x_3726_);
lean_ctor_set(v___x_3727_, 1, v___f_3719_);
v___x_3728_ = l_StateRefT_x27_instMonad___redArg(v___x_3727_);
v_toApplicative_3729_ = lean_ctor_get(v___x_3728_, 0);
v_isSharedCheck_3787_ = !lean_is_exclusive(v___x_3728_);
if (v_isSharedCheck_3787_ == 0)
{
lean_object* v_unused_3788_; 
v_unused_3788_ = lean_ctor_get(v___x_3728_, 1);
lean_dec(v_unused_3788_);
v___x_3731_ = v___x_3728_;
v_isShared_3732_ = v_isSharedCheck_3787_;
goto v_resetjp_3730_;
}
else
{
lean_inc(v_toApplicative_3729_);
lean_dec(v___x_3728_);
v___x_3731_ = lean_box(0);
v_isShared_3732_ = v_isSharedCheck_3787_;
goto v_resetjp_3730_;
}
v_resetjp_3730_:
{
lean_object* v_toFunctor_3733_; lean_object* v_toSeq_3734_; lean_object* v_toSeqLeft_3735_; lean_object* v_toSeqRight_3736_; lean_object* v___x_3738_; uint8_t v_isShared_3739_; uint8_t v_isSharedCheck_3785_; 
v_toFunctor_3733_ = lean_ctor_get(v_toApplicative_3729_, 0);
v_toSeq_3734_ = lean_ctor_get(v_toApplicative_3729_, 2);
v_toSeqLeft_3735_ = lean_ctor_get(v_toApplicative_3729_, 3);
v_toSeqRight_3736_ = lean_ctor_get(v_toApplicative_3729_, 4);
v_isSharedCheck_3785_ = !lean_is_exclusive(v_toApplicative_3729_);
if (v_isSharedCheck_3785_ == 0)
{
lean_object* v_unused_3786_; 
v_unused_3786_ = lean_ctor_get(v_toApplicative_3729_, 1);
lean_dec(v_unused_3786_);
v___x_3738_ = v_toApplicative_3729_;
v_isShared_3739_ = v_isSharedCheck_3785_;
goto v_resetjp_3737_;
}
else
{
lean_inc(v_toSeqRight_3736_);
lean_inc(v_toSeqLeft_3735_);
lean_inc(v_toSeq_3734_);
lean_inc(v_toFunctor_3733_);
lean_dec(v_toApplicative_3729_);
v___x_3738_ = lean_box(0);
v_isShared_3739_ = v_isSharedCheck_3785_;
goto v_resetjp_3737_;
}
v_resetjp_3737_:
{
lean_object* v___f_3740_; lean_object* v___f_3741_; lean_object* v___f_3742_; lean_object* v___f_3743_; lean_object* v___x_3744_; lean_object* v___f_3745_; lean_object* v___f_3746_; lean_object* v___f_3747_; lean_object* v___x_3749_; 
v___f_3740_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__4));
v___f_3741_ = ((lean_object*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___closed__5));
lean_inc_ref(v_toFunctor_3733_);
v___f_3742_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_3742_, 0, v_toFunctor_3733_);
v___f_3743_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3743_, 0, v_toFunctor_3733_);
v___x_3744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3744_, 0, v___f_3742_);
lean_ctor_set(v___x_3744_, 1, v___f_3743_);
v___f_3745_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_3745_, 0, v_toSeqRight_3736_);
v___f_3746_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_3746_, 0, v_toSeqLeft_3735_);
v___f_3747_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_3747_, 0, v_toSeq_3734_);
if (v_isShared_3739_ == 0)
{
lean_ctor_set(v___x_3738_, 4, v___f_3745_);
lean_ctor_set(v___x_3738_, 3, v___f_3746_);
lean_ctor_set(v___x_3738_, 2, v___f_3747_);
lean_ctor_set(v___x_3738_, 1, v___f_3740_);
lean_ctor_set(v___x_3738_, 0, v___x_3744_);
v___x_3749_ = v___x_3738_;
goto v_reusejp_3748_;
}
else
{
lean_object* v_reuseFailAlloc_3784_; 
v_reuseFailAlloc_3784_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3784_, 0, v___x_3744_);
lean_ctor_set(v_reuseFailAlloc_3784_, 1, v___f_3740_);
lean_ctor_set(v_reuseFailAlloc_3784_, 2, v___f_3747_);
lean_ctor_set(v_reuseFailAlloc_3784_, 3, v___f_3746_);
lean_ctor_set(v_reuseFailAlloc_3784_, 4, v___f_3745_);
v___x_3749_ = v_reuseFailAlloc_3784_;
goto v_reusejp_3748_;
}
v_reusejp_3748_:
{
lean_object* v___x_3751_; 
if (v_isShared_3732_ == 0)
{
lean_ctor_set(v___x_3731_, 1, v___f_3741_);
lean_ctor_set(v___x_3731_, 0, v___x_3749_);
v___x_3751_ = v___x_3731_;
goto v_reusejp_3750_;
}
else
{
lean_object* v_reuseFailAlloc_3783_; 
v_reuseFailAlloc_3783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3783_, 0, v___x_3749_);
lean_ctor_set(v_reuseFailAlloc_3783_, 1, v___f_3741_);
v___x_3751_ = v_reuseFailAlloc_3783_;
goto v_reusejp_3750_;
}
v_reusejp_3750_:
{
lean_object* v___x_3752_; lean_object* v___x_3753_; uint8_t v___x_3754_; 
v___x_3752_ = lean_array_get_size(v_acc_3706_);
v___x_3753_ = lean_array_get_size(v_declInfos_3703_);
v___x_3754_ = lean_nat_dec_lt(v___x_3752_, v___x_3753_);
if (v___x_3754_ == 0)
{
lean_object* v___x_3755_; 
lean_dec_ref(v___x_3751_);
lean_dec_ref(v_declInfos_3703_);
lean_inc(v___y_3710_);
lean_inc_ref(v___y_3709_);
lean_inc(v___y_3708_);
lean_inc_ref(v___y_3707_);
v___x_3755_ = lean_apply_6(v_k_3704_, v_acc_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_, lean_box(0));
return v___x_3755_;
}
else
{
lean_object* v___x_3756_; uint8_t v___x_3757_; lean_object* v___x_3758_; lean_object* v___f_3759_; lean_object* v___f_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v_snd_3765_; lean_object* v_fst_3766_; lean_object* v_fst_3767_; lean_object* v_snd_3768_; lean_object* v___x_3769_; lean_object* v___f_3770_; lean_object* v___x_3771_; 
v___x_3756_ = lean_box(0);
v___x_3757_ = 0;
v___x_3758_ = l_Lean_instInhabitedExpr;
v___f_3759_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16_spec__23___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3759_, 0, v___x_3751_);
lean_closure_set(v___f_3759_, 1, v___x_3758_);
v___f_3760_ = lean_alloc_closure((void*)(l_Pi_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3760_, 0, v___f_3759_);
v___x_3761_ = lean_box(v___x_3757_);
v___x_3762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3762_, 0, v___x_3761_);
lean_ctor_set(v___x_3762_, 1, v___f_3760_);
v___x_3763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3763_, 0, v___x_3756_);
lean_ctor_set(v___x_3763_, 1, v___x_3762_);
v___x_3764_ = lean_array_get(v___x_3763_, v_declInfos_3703_, v___x_3752_);
lean_dec_ref_known(v___x_3763_, 2);
v_snd_3765_ = lean_ctor_get(v___x_3764_, 1);
lean_inc(v_snd_3765_);
v_fst_3766_ = lean_ctor_get(v___x_3764_, 0);
lean_inc(v_fst_3766_);
lean_dec(v___x_3764_);
v_fst_3767_ = lean_ctor_get(v_snd_3765_, 0);
lean_inc(v_fst_3767_);
v_snd_3768_ = lean_ctor_get(v_snd_3765_, 1);
lean_inc(v_snd_3768_);
lean_dec(v_snd_3765_);
v___x_3769_ = lean_box(v_kind_3705_);
lean_inc_ref(v_acc_3706_);
v___f_3770_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1___boxed), 10, 4);
lean_closure_set(v___f_3770_, 0, v_acc_3706_);
lean_closure_set(v___f_3770_, 1, v_declInfos_3703_);
lean_closure_set(v___f_3770_, 2, v_k_3704_);
lean_closure_set(v___f_3770_, 3, v___x_3769_);
lean_inc(v___y_3710_);
lean_inc_ref(v___y_3709_);
lean_inc(v___y_3708_);
lean_inc_ref(v___y_3707_);
v___x_3771_ = lean_apply_6(v_snd_3768_, v_acc_3706_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_, lean_box(0));
if (lean_obj_tag(v___x_3771_) == 0)
{
lean_object* v_a_3772_; uint8_t v___x_3773_; lean_object* v___x_3774_; 
v_a_3772_ = lean_ctor_get(v___x_3771_, 0);
lean_inc(v_a_3772_);
lean_dec_ref_known(v___x_3771_, 1);
v___x_3773_ = lean_unbox(v_fst_3767_);
lean_dec(v_fst_3767_);
v___x_3774_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v_fst_3766_, v___x_3773_, v_a_3772_, v___f_3770_, v_kind_3705_, v___y_3707_, v___y_3708_, v___y_3709_, v___y_3710_);
return v___x_3774_;
}
else
{
lean_object* v_a_3775_; lean_object* v___x_3777_; uint8_t v_isShared_3778_; uint8_t v_isSharedCheck_3782_; 
lean_dec_ref(v___f_3770_);
lean_dec(v_fst_3767_);
lean_dec(v_fst_3766_);
v_a_3775_ = lean_ctor_get(v___x_3771_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v___x_3771_);
if (v_isSharedCheck_3782_ == 0)
{
v___x_3777_ = v___x_3771_;
v_isShared_3778_ = v_isSharedCheck_3782_;
goto v_resetjp_3776_;
}
else
{
lean_inc(v_a_3775_);
lean_dec(v___x_3771_);
v___x_3777_ = lean_box(0);
v_isShared_3778_ = v_isSharedCheck_3782_;
goto v_resetjp_3776_;
}
v_resetjp_3776_:
{
lean_object* v___x_3780_; 
if (v_isShared_3778_ == 0)
{
v___x_3780_ = v___x_3777_;
goto v_reusejp_3779_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v_a_3775_);
v___x_3780_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3779_;
}
v_reusejp_3779_:
{
return v___x_3780_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___lam__1(lean_object* v_acc_3789_, lean_object* v_declInfos_3790_, lean_object* v_k_3791_, uint8_t v_kind_3792_, lean_object* v_x_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_){
_start:
{
lean_object* v___x_3799_; lean_object* v___x_3800_; 
v___x_3799_ = lean_array_push(v_acc_3789_, v_x_3793_);
v___x_3800_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3790_, v_k_3791_, v_kind_3792_, v___x_3799_, v___y_3794_, v___y_3795_, v___y_3796_, v___y_3797_);
return v___x_3800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6___boxed(lean_object* v_declInfos_3801_, lean_object* v_k_3802_, lean_object* v_kind_3803_, lean_object* v_acc_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_){
_start:
{
uint8_t v_kind_boxed_3810_; lean_object* v_res_3811_; 
v_kind_boxed_3810_ = lean_unbox(v_kind_3803_);
v_res_3811_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3801_, v_k_3802_, v_kind_boxed_3810_, v_acc_3804_, v___y_3805_, v___y_3806_, v___y_3807_, v___y_3808_);
lean_dec(v___y_3808_);
lean_dec_ref(v___y_3807_);
lean_dec(v___y_3806_);
lean_dec_ref(v___y_3805_);
return v_res_3811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(lean_object* v_declInfos_3812_, lean_object* v_k_3813_, uint8_t v_kind_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_){
_start:
{
lean_object* v___x_3820_; lean_object* v___x_3821_; 
v___x_3820_ = ((lean_object*)(l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__16___closed__0));
v___x_3821_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDecls_loop___at___00Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5_spec__6(v_declInfos_3812_, v_k_3813_, v_kind_3814_, v___x_3820_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_);
return v___x_3821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5___boxed(lean_object* v_declInfos_3822_, lean_object* v_k_3823_, lean_object* v_kind_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_){
_start:
{
uint8_t v_kind_boxed_3830_; lean_object* v_res_3831_; 
v_kind_boxed_3830_ = lean_unbox(v_kind_3824_);
v_res_3831_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(v_declInfos_3822_, v_k_3823_, v_kind_boxed_3830_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_);
lean_dec(v___y_3828_);
lean_dec_ref(v___y_3827_);
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3825_);
return v_res_3831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(lean_object* v_declInfos_3832_, lean_object* v_k_3833_, uint8_t v_kind_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_){
_start:
{
size_t v_sz_3840_; size_t v___x_3841_; lean_object* v___x_3842_; lean_object* v___x_3843_; 
v_sz_3840_ = lean_array_size(v_declInfos_3832_);
v___x_3841_ = ((size_t)0ULL);
v___x_3842_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__10_spec__15(v_sz_3840_, v___x_3841_, v_declInfos_3832_);
v___x_3843_ = l_Lean_Meta_withLocalDecls___at___00Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4_spec__5(v___x_3842_, v_k_3833_, v_kind_3834_, v___y_3835_, v___y_3836_, v___y_3837_, v___y_3838_);
return v___x_3843_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4___boxed(lean_object* v_declInfos_3844_, lean_object* v_k_3845_, lean_object* v_kind_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_){
_start:
{
uint8_t v_kind_boxed_3852_; lean_object* v_res_3853_; 
v_kind_boxed_3852_ = lean_unbox(v_kind_3846_);
v_res_3853_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(v_declInfos_3844_, v_k_3845_, v_kind_boxed_3852_, v___y_3847_, v___y_3848_, v___y_3849_, v___y_3850_);
lean_dec(v___y_3850_);
lean_dec_ref(v___y_3849_);
lean_dec(v___y_3848_);
lean_dec_ref(v___y_3847_);
return v_res_3853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(lean_object* v_declInfos_3854_, lean_object* v_k_3855_, uint8_t v_kind_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_){
_start:
{
size_t v_sz_3862_; size_t v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; 
v_sz_3862_ = lean_array_size(v_declInfos_3854_);
v___x_3863_ = ((size_t)0ULL);
v___x_3864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtorHet_spec__8_spec__9(v_sz_3862_, v___x_3863_, v_declInfos_3854_);
v___x_3865_ = l_Lean_Meta_withLocalDeclsD___at___00Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4_spec__4(v___x_3864_, v_k_3855_, v_kind_3856_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4___boxed(lean_object* v_declInfos_3866_, lean_object* v_k_3867_, lean_object* v_kind_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_){
_start:
{
uint8_t v_kind_boxed_3874_; lean_object* v_res_3875_; 
v_kind_boxed_3874_ = lean_unbox(v_kind_3868_);
v_res_3875_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(v_declInfos_3866_, v_k_3867_, v_kind_boxed_3874_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
lean_dec(v___y_3872_);
lean_dec_ref(v___y_3871_);
lean_dec(v___y_3870_);
lean_dec_ref(v___y_3869_);
return v_res_3875_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; 
v___x_3878_ = lean_box(0);
v___x_3879_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__0));
v___x_3880_ = l_Lean_mkConst(v___x_3879_, v___x_3878_);
return v___x_3880_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(lean_object* v___x_3881_, lean_object* v_v_3882_, lean_object* v___x_3883_, lean_object* v___x_3884_, lean_object* v___x_3885_, lean_object* v_motive_3886_, uint8_t v___x_3887_, uint8_t v___x_3888_, uint8_t v___x_3889_, lean_object* v_zs12_3890_, lean_object* v_is_3891_, lean_object* v_fields1_3892_, lean_object* v_fields2_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_){
_start:
{
lean_object* v___y_3900_; lean_object* v___y_3901_; lean_object* v_e_3909_; lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; 
lean_inc_ref(v___x_3885_);
v___x_3919_ = l_Lean_mkAppN(v___x_3885_, v_fields1_3892_);
v___x_3920_ = l_Lean_mkAppN(v___x_3885_, v_fields2_3893_);
lean_inc(v___x_3883_);
v___x_3921_ = l_Lean_mkNatLit(v___x_3883_);
v___x_3922_ = l_Lean_Meta_mkEqRefl(v___x_3921_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_);
if (lean_obj_tag(v___x_3922_) == 0)
{
lean_object* v_a_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; 
v_a_3923_ = lean_ctor_get(v___x_3922_, 0);
lean_inc(v_a_3923_);
lean_dec_ref_known(v___x_3922_, 1);
v___x_3924_ = lean_unsigned_to_nat(3u);
v___x_3925_ = lean_mk_empty_array_with_capacity(v___x_3924_);
v___x_3926_ = lean_array_push(v___x_3925_, v___x_3919_);
v___x_3927_ = lean_array_push(v___x_3926_, v___x_3920_);
v___x_3928_ = lean_array_push(v___x_3927_, v_a_3923_);
v___x_3929_ = l_Array_append___redArg(v_is_3891_, v___x_3928_);
lean_dec_ref(v___x_3928_);
v___x_3930_ = l_Lean_mkAppN(v_motive_3886_, v___x_3929_);
lean_dec_ref(v___x_3929_);
v___x_3931_ = l_Lean_Meta_mkForallFVars(v_zs12_3890_, v___x_3930_, v___x_3887_, v___x_3888_, v___x_3888_, v___x_3889_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_);
if (lean_obj_tag(v___x_3931_) == 0)
{
lean_object* v_a_3932_; lean_object* v___x_3933_; uint8_t v___x_3934_; 
v_a_3932_ = lean_ctor_get(v___x_3931_, 0);
lean_inc(v_a_3932_);
lean_dec_ref_known(v___x_3931_, 1);
v___x_3933_ = lean_array_get_size(v_zs12_3890_);
v___x_3934_ = lean_nat_dec_eq(v___x_3933_, v___x_3881_);
if (v___x_3934_ == 0)
{
v_e_3909_ = v_a_3932_;
goto v___jp_3908_;
}
else
{
lean_object* v___x_3935_; lean_object* v___x_3936_; 
v___x_3935_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___closed__1);
v___x_3936_ = l_Lean_mkArrow(v___x_3935_, v_a_3932_, v___y_3896_, v___y_3897_);
if (lean_obj_tag(v___x_3936_) == 0)
{
lean_object* v_a_3937_; 
v_a_3937_ = lean_ctor_get(v___x_3936_, 0);
lean_inc(v_a_3937_);
lean_dec_ref_known(v___x_3936_, 1);
v_e_3909_ = v_a_3937_;
goto v___jp_3908_;
}
else
{
lean_object* v_a_3938_; lean_object* v___x_3940_; uint8_t v_isShared_3941_; uint8_t v_isSharedCheck_3945_; 
lean_dec(v___x_3883_);
lean_dec(v_v_3882_);
lean_dec(v___x_3881_);
v_a_3938_ = lean_ctor_get(v___x_3936_, 0);
v_isSharedCheck_3945_ = !lean_is_exclusive(v___x_3936_);
if (v_isSharedCheck_3945_ == 0)
{
v___x_3940_ = v___x_3936_;
v_isShared_3941_ = v_isSharedCheck_3945_;
goto v_resetjp_3939_;
}
else
{
lean_inc(v_a_3938_);
lean_dec(v___x_3936_);
v___x_3940_ = lean_box(0);
v_isShared_3941_ = v_isSharedCheck_3945_;
goto v_resetjp_3939_;
}
v_resetjp_3939_:
{
lean_object* v___x_3943_; 
if (v_isShared_3941_ == 0)
{
v___x_3943_ = v___x_3940_;
goto v_reusejp_3942_;
}
else
{
lean_object* v_reuseFailAlloc_3944_; 
v_reuseFailAlloc_3944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3944_, 0, v_a_3938_);
v___x_3943_ = v_reuseFailAlloc_3944_;
goto v_reusejp_3942_;
}
v_reusejp_3942_:
{
return v___x_3943_;
}
}
}
}
}
else
{
lean_object* v_a_3946_; lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3953_; 
lean_dec(v___x_3883_);
lean_dec(v_v_3882_);
lean_dec(v___x_3881_);
v_a_3946_ = lean_ctor_get(v___x_3931_, 0);
v_isSharedCheck_3953_ = !lean_is_exclusive(v___x_3931_);
if (v_isSharedCheck_3953_ == 0)
{
v___x_3948_ = v___x_3931_;
v_isShared_3949_ = v_isSharedCheck_3953_;
goto v_resetjp_3947_;
}
else
{
lean_inc(v_a_3946_);
lean_dec(v___x_3931_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3953_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___x_3951_; 
if (v_isShared_3949_ == 0)
{
v___x_3951_ = v___x_3948_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3952_; 
v_reuseFailAlloc_3952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3952_, 0, v_a_3946_);
v___x_3951_ = v_reuseFailAlloc_3952_;
goto v_reusejp_3950_;
}
v_reusejp_3950_:
{
return v___x_3951_;
}
}
}
}
else
{
lean_object* v_a_3954_; lean_object* v___x_3956_; uint8_t v_isShared_3957_; uint8_t v_isSharedCheck_3961_; 
lean_dec_ref(v___x_3920_);
lean_dec_ref(v___x_3919_);
lean_dec_ref(v_is_3891_);
lean_dec_ref(v_motive_3886_);
lean_dec(v___x_3883_);
lean_dec(v_v_3882_);
lean_dec(v___x_3881_);
v_a_3954_ = lean_ctor_get(v___x_3922_, 0);
v_isSharedCheck_3961_ = !lean_is_exclusive(v___x_3922_);
if (v_isSharedCheck_3961_ == 0)
{
v___x_3956_ = v___x_3922_;
v_isShared_3957_ = v_isSharedCheck_3961_;
goto v_resetjp_3955_;
}
else
{
lean_inc(v_a_3954_);
lean_dec(v___x_3922_);
v___x_3956_ = lean_box(0);
v_isShared_3957_ = v_isSharedCheck_3961_;
goto v_resetjp_3955_;
}
v_resetjp_3955_:
{
lean_object* v___x_3959_; 
if (v_isShared_3957_ == 0)
{
v___x_3959_ = v___x_3956_;
goto v_reusejp_3958_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v_a_3954_);
v___x_3959_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3958_;
}
v_reusejp_3958_:
{
return v___x_3959_;
}
}
}
v___jp_3899_:
{
lean_object* v___x_3902_; uint8_t v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; 
v___x_3902_ = lean_array_get_size(v_zs12_3890_);
v___x_3903_ = lean_nat_dec_eq(v___x_3902_, v___x_3881_);
v___x_3904_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_3904_, 0, v___x_3902_);
lean_ctor_set(v___x_3904_, 1, v___x_3881_);
lean_ctor_set_uint8(v___x_3904_, sizeof(void*)*2, v___x_3903_);
v___x_3905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3905_, 0, v___y_3901_);
lean_ctor_set(v___x_3905_, 1, v___y_3900_);
v___x_3906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3906_, 0, v___x_3905_);
lean_ctor_set(v___x_3906_, 1, v___x_3904_);
v___x_3907_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3907_, 0, v___x_3906_);
return v___x_3907_;
}
v___jp_3908_:
{
if (lean_obj_tag(v_v_3882_) == 1)
{
lean_object* v_str_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; 
lean_dec(v___x_3883_);
v_str_3910_ = lean_ctor_get(v_v_3882_, 1);
lean_inc_ref(v_str_3910_);
lean_dec_ref_known(v_v_3882_, 2);
v___x_3911_ = lean_box(0);
v___x_3912_ = l_Lean_Name_str___override(v___x_3911_, v_str_3910_);
v___y_3900_ = v_e_3909_;
v___y_3901_ = v___x_3912_;
goto v___jp_3899_;
}
else
{
lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___x_3916_; lean_object* v___x_3917_; lean_object* v___x_3918_; 
lean_dec(v_v_3882_);
v___x_3913_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__7___redArg___lam__0___closed__0));
v___x_3914_ = lean_nat_add(v___x_3883_, v___x_3884_);
lean_dec(v___x_3883_);
v___x_3915_ = l_Nat_reprFast(v___x_3914_);
lean_dec(v___x_3914_);
v___x_3916_ = lean_string_append(v___x_3913_, v___x_3915_);
lean_dec_ref(v___x_3915_);
v___x_3917_ = lean_box(0);
v___x_3918_ = l_Lean_Name_str___override(v___x_3917_, v___x_3916_);
v___y_3900_ = v_e_3909_;
v___y_3901_ = v___x_3918_;
goto v___jp_3899_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_3962_ = _args[0];
lean_object* v_v_3963_ = _args[1];
lean_object* v___x_3964_ = _args[2];
lean_object* v___x_3965_ = _args[3];
lean_object* v___x_3966_ = _args[4];
lean_object* v_motive_3967_ = _args[5];
lean_object* v___x_3968_ = _args[6];
lean_object* v___x_3969_ = _args[7];
lean_object* v___x_3970_ = _args[8];
lean_object* v_zs12_3971_ = _args[9];
lean_object* v_is_3972_ = _args[10];
lean_object* v_fields1_3973_ = _args[11];
lean_object* v_fields2_3974_ = _args[12];
lean_object* v___y_3975_ = _args[13];
lean_object* v___y_3976_ = _args[14];
lean_object* v___y_3977_ = _args[15];
lean_object* v___y_3978_ = _args[16];
lean_object* v___y_3979_ = _args[17];
_start:
{
uint8_t v___x_16446__boxed_3980_; uint8_t v___x_16447__boxed_3981_; uint8_t v___x_16448__boxed_3982_; lean_object* v_res_3983_; 
v___x_16446__boxed_3980_ = lean_unbox(v___x_3968_);
v___x_16447__boxed_3981_ = lean_unbox(v___x_3969_);
v___x_16448__boxed_3982_ = lean_unbox(v___x_3970_);
v_res_3983_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0(v___x_3962_, v_v_3963_, v___x_3964_, v___x_3965_, v___x_3966_, v_motive_3967_, v___x_16446__boxed_3980_, v___x_16447__boxed_3981_, v___x_16448__boxed_3982_, v_zs12_3971_, v_is_3972_, v_fields1_3973_, v_fields2_3974_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_);
lean_dec(v___y_3978_);
lean_dec_ref(v___y_3977_);
lean_dec(v___y_3976_);
lean_dec_ref(v___y_3975_);
lean_dec_ref(v_fields2_3974_);
lean_dec_ref(v_fields1_3973_);
lean_dec_ref(v_zs12_3971_);
lean_dec(v___x_3965_);
return v_res_3983_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(lean_object* v_tail_3984_, lean_object* v_params_3985_, lean_object* v_motive_3986_, size_t v_sz_3987_, size_t v_i_3988_, lean_object* v_bs_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_, lean_object* v___y_3993_){
_start:
{
uint8_t v___x_3995_; 
v___x_3995_ = lean_usize_dec_lt(v_i_3988_, v_sz_3987_);
if (v___x_3995_ == 0)
{
lean_object* v___x_3996_; 
lean_dec_ref(v_motive_3986_);
lean_dec(v_tail_3984_);
v___x_3996_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3996_, 0, v_bs_3989_);
return v___x_3996_;
}
else
{
lean_object* v___x_3997_; lean_object* v___x_3998_; uint8_t v___x_3999_; uint8_t v___x_4000_; lean_object* v_v_4001_; lean_object* v_bs_x27_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___f_4009_; lean_object* v___x_4010_; 
v___x_3997_ = lean_unsigned_to_nat(0u);
v___x_3998_ = lean_unsigned_to_nat(1u);
v___x_3999_ = 0;
v___x_4000_ = 1;
v_v_4001_ = lean_array_uget(v_bs_3989_, v_i_3988_);
v_bs_x27_4002_ = lean_array_uset(v_bs_3989_, v_i_3988_, v___x_3997_);
v___x_4003_ = lean_usize_to_nat(v_i_3988_);
lean_inc(v_tail_3984_);
lean_inc(v_v_4001_);
v___x_4004_ = l_Lean_mkConst(v_v_4001_, v_tail_3984_);
v___x_4005_ = l_Lean_mkAppN(v___x_4004_, v_params_3985_);
v___x_4006_ = lean_box(v___x_3999_);
v___x_4007_ = lean_box(v___x_3995_);
v___x_4008_ = lean_box(v___x_4000_);
lean_inc_ref(v_motive_3986_);
lean_inc_ref(v___x_4005_);
v___f_4009_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___lam__0___boxed), 18, 9);
lean_closure_set(v___f_4009_, 0, v___x_3997_);
lean_closure_set(v___f_4009_, 1, v_v_4001_);
lean_closure_set(v___f_4009_, 2, v___x_4003_);
lean_closure_set(v___f_4009_, 3, v___x_3998_);
lean_closure_set(v___f_4009_, 4, v___x_4005_);
lean_closure_set(v___f_4009_, 5, v_motive_3986_);
lean_closure_set(v___f_4009_, 6, v___x_4006_);
lean_closure_set(v___f_4009_, 7, v___x_4007_);
lean_closure_set(v___f_4009_, 8, v___x_4008_);
v___x_4010_ = l_Lean_Meta_withSharedCtorIndices___redArg(v___x_4005_, v___f_4009_, v___y_3990_, v___y_3991_, v___y_3992_, v___y_3993_);
if (lean_obj_tag(v___x_4010_) == 0)
{
lean_object* v_a_4011_; size_t v___x_4012_; size_t v___x_4013_; lean_object* v___x_4014_; 
v_a_4011_ = lean_ctor_get(v___x_4010_, 0);
lean_inc(v_a_4011_);
lean_dec_ref_known(v___x_4010_, 1);
v___x_4012_ = ((size_t)1ULL);
v___x_4013_ = lean_usize_add(v_i_3988_, v___x_4012_);
v___x_4014_ = lean_array_uset(v_bs_x27_4002_, v_i_3988_, v_a_4011_);
v_i_3988_ = v___x_4013_;
v_bs_3989_ = v___x_4014_;
goto _start;
}
else
{
lean_object* v_a_4016_; lean_object* v___x_4018_; uint8_t v_isShared_4019_; uint8_t v_isSharedCheck_4023_; 
lean_dec_ref(v_bs_x27_4002_);
lean_dec_ref(v_motive_3986_);
lean_dec(v_tail_3984_);
v_a_4016_ = lean_ctor_get(v___x_4010_, 0);
v_isSharedCheck_4023_ = !lean_is_exclusive(v___x_4010_);
if (v_isSharedCheck_4023_ == 0)
{
v___x_4018_ = v___x_4010_;
v_isShared_4019_ = v_isSharedCheck_4023_;
goto v_resetjp_4017_;
}
else
{
lean_inc(v_a_4016_);
lean_dec(v___x_4010_);
v___x_4018_ = lean_box(0);
v_isShared_4019_ = v_isSharedCheck_4023_;
goto v_resetjp_4017_;
}
v_resetjp_4017_:
{
lean_object* v___x_4021_; 
if (v_isShared_4019_ == 0)
{
v___x_4021_ = v___x_4018_;
goto v_reusejp_4020_;
}
else
{
lean_object* v_reuseFailAlloc_4022_; 
v_reuseFailAlloc_4022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4022_, 0, v_a_4016_);
v___x_4021_ = v_reuseFailAlloc_4022_;
goto v_reusejp_4020_;
}
v_reusejp_4020_:
{
return v___x_4021_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg___boxed(lean_object* v_tail_4024_, lean_object* v_params_4025_, lean_object* v_motive_4026_, lean_object* v_sz_4027_, lean_object* v_i_4028_, lean_object* v_bs_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_){
_start:
{
size_t v_sz_boxed_4035_; size_t v_i_boxed_4036_; lean_object* v_res_4037_; 
v_sz_boxed_4035_ = lean_unbox_usize(v_sz_4027_);
lean_dec(v_sz_4027_);
v_i_boxed_4036_ = lean_unbox_usize(v_i_4028_);
lean_dec(v_i_4028_);
v_res_4037_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4024_, v_params_4025_, v_motive_4026_, v_sz_boxed_4035_, v_i_boxed_4036_, v_bs_4029_, v___y_4030_, v___y_4031_, v___y_4032_, v___y_4033_);
lean_dec(v___y_4033_);
lean_dec_ref(v___y_4032_);
lean_dec(v___y_4031_);
lean_dec_ref(v___y_4030_);
lean_dec_ref(v_params_4025_);
return v_res_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6(lean_object* v_ctors_4040_, lean_object* v_tail_4041_, lean_object* v_params_4042_, lean_object* v_numIndices_4043_, lean_object* v___x_4044_, lean_object* v___x_4045_, uint8_t v___x_4046_, uint8_t v___x_4047_, uint8_t v___x_4048_, lean_object* v_is_4049_, lean_object* v___x_4050_, lean_object* v___x_4051_, lean_object* v___x_4052_, lean_object* v___x_4053_, lean_object* v___x_4054_, lean_object* v___x_4055_, lean_object* v_heq_4056_, lean_object* v_val_4057_, lean_object* v___x_4058_, lean_object* v_declName_4059_, lean_object* v_levelParams_4060_, lean_object* v___x_4061_, lean_object* v___x_4062_, lean_object* v_numParams_4063_, lean_object* v___x_4064_, lean_object* v_motive_4065_, lean_object* v___y_4066_, lean_object* v___y_4067_, lean_object* v___y_4068_, lean_object* v___y_4069_){
_start:
{
lean_object* v___x_4071_; size_t v_sz_4072_; size_t v___x_4073_; lean_object* v___x_4074_; 
v___x_4071_ = lean_array_mk(v_ctors_4040_);
v_sz_4072_ = lean_array_size(v___x_4071_);
v___x_4073_ = ((size_t)0ULL);
lean_inc_ref(v___x_4071_);
lean_inc_ref(v_motive_4065_);
lean_inc(v_tail_4041_);
v___x_4074_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4041_, v_params_4042_, v_motive_4065_, v_sz_4072_, v___x_4073_, v___x_4071_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
if (lean_obj_tag(v___x_4074_) == 0)
{
lean_object* v_a_4075_; lean_object* v___x_4076_; lean_object* v_fst_4077_; lean_object* v_snd_4078_; lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v___f_4084_; uint8_t v___x_4085_; lean_object* v___x_4086_; 
v_a_4075_ = lean_ctor_get(v___x_4074_, 0);
lean_inc(v_a_4075_);
lean_dec_ref_known(v___x_4074_, 1);
v___x_4076_ = l_Array_unzip___redArg(v_a_4075_);
lean_dec(v_a_4075_);
v_fst_4077_ = lean_ctor_get(v___x_4076_, 0);
lean_inc(v_fst_4077_);
v_snd_4078_ = lean_ctor_get(v___x_4076_, 1);
lean_inc(v_snd_4078_);
lean_dec_ref(v___x_4076_);
v___x_4079_ = lean_box(v___x_4046_);
v___x_4080_ = lean_box(v___x_4047_);
v___x_4081_ = lean_box(v___x_4048_);
v___x_4082_ = lean_box_usize(v_sz_4072_);
v___x_4083_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___lam__6___boxed__const__1));
v___f_4084_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__5___boxed), 35, 29);
lean_closure_set(v___f_4084_, 0, v_numIndices_4043_);
lean_closure_set(v___f_4084_, 1, v___x_4044_);
lean_closure_set(v___f_4084_, 2, v_motive_4065_);
lean_closure_set(v___f_4084_, 3, v___x_4045_);
lean_closure_set(v___f_4084_, 4, v___x_4079_);
lean_closure_set(v___f_4084_, 5, v___x_4080_);
lean_closure_set(v___f_4084_, 6, v___x_4081_);
lean_closure_set(v___f_4084_, 7, v_is_4049_);
lean_closure_set(v___f_4084_, 8, v___x_4050_);
lean_closure_set(v___f_4084_, 9, v___x_4051_);
lean_closure_set(v___f_4084_, 10, v___x_4052_);
lean_closure_set(v___f_4084_, 11, v___x_4053_);
lean_closure_set(v___f_4084_, 12, v_params_4042_);
lean_closure_set(v___f_4084_, 13, v___x_4054_);
lean_closure_set(v___f_4084_, 14, v___x_4055_);
lean_closure_set(v___f_4084_, 15, v_heq_4056_);
lean_closure_set(v___f_4084_, 16, v_val_4057_);
lean_closure_set(v___f_4084_, 17, v_tail_4041_);
lean_closure_set(v___f_4084_, 18, v___x_4082_);
lean_closure_set(v___f_4084_, 19, v___x_4083_);
lean_closure_set(v___f_4084_, 20, v___x_4071_);
lean_closure_set(v___f_4084_, 21, v___x_4058_);
lean_closure_set(v___f_4084_, 22, v_declName_4059_);
lean_closure_set(v___f_4084_, 23, v_levelParams_4060_);
lean_closure_set(v___f_4084_, 24, v___x_4061_);
lean_closure_set(v___f_4084_, 25, v___x_4062_);
lean_closure_set(v___f_4084_, 26, v_numParams_4063_);
lean_closure_set(v___f_4084_, 27, v_snd_4078_);
lean_closure_set(v___f_4084_, 28, v___x_4064_);
v___x_4085_ = 0;
v___x_4086_ = l_Lean_Meta_withLocalDeclsDND___at___00Lean_mkCasesOnSameCtor_spec__4(v_fst_4077_, v___f_4084_, v___x_4085_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
return v___x_4086_;
}
else
{
lean_object* v_a_4087_; lean_object* v___x_4089_; uint8_t v_isShared_4090_; uint8_t v_isSharedCheck_4094_; 
lean_dec_ref(v___x_4071_);
lean_dec_ref(v_motive_4065_);
lean_dec_ref(v___x_4064_);
lean_dec(v_numParams_4063_);
lean_dec(v___x_4062_);
lean_dec(v___x_4061_);
lean_dec(v_levelParams_4060_);
lean_dec(v_declName_4059_);
lean_dec_ref(v___x_4058_);
lean_dec_ref(v_val_4057_);
lean_dec_ref(v_heq_4056_);
lean_dec_ref(v___x_4055_);
lean_dec_ref(v___x_4054_);
lean_dec(v___x_4053_);
lean_dec(v___x_4052_);
lean_dec_ref(v___x_4051_);
lean_dec_ref(v___x_4050_);
lean_dec_ref(v_is_4049_);
lean_dec_ref(v___x_4045_);
lean_dec(v___x_4044_);
lean_dec(v_numIndices_4043_);
lean_dec_ref(v_params_4042_);
lean_dec(v_tail_4041_);
v_a_4087_ = lean_ctor_get(v___x_4074_, 0);
v_isSharedCheck_4094_ = !lean_is_exclusive(v___x_4074_);
if (v_isSharedCheck_4094_ == 0)
{
v___x_4089_ = v___x_4074_;
v_isShared_4090_ = v_isSharedCheck_4094_;
goto v_resetjp_4088_;
}
else
{
lean_inc(v_a_4087_);
lean_dec(v___x_4074_);
v___x_4089_ = lean_box(0);
v_isShared_4090_ = v_isSharedCheck_4094_;
goto v_resetjp_4088_;
}
v_resetjp_4088_:
{
lean_object* v___x_4092_; 
if (v_isShared_4090_ == 0)
{
v___x_4092_ = v___x_4089_;
goto v_reusejp_4091_;
}
else
{
lean_object* v_reuseFailAlloc_4093_; 
v_reuseFailAlloc_4093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4093_, 0, v_a_4087_);
v___x_4092_ = v_reuseFailAlloc_4093_;
goto v_reusejp_4091_;
}
v_reusejp_4091_:
{
return v___x_4092_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__6___boxed(lean_object** _args){
lean_object* v_ctors_4095_ = _args[0];
lean_object* v_tail_4096_ = _args[1];
lean_object* v_params_4097_ = _args[2];
lean_object* v_numIndices_4098_ = _args[3];
lean_object* v___x_4099_ = _args[4];
lean_object* v___x_4100_ = _args[5];
lean_object* v___x_4101_ = _args[6];
lean_object* v___x_4102_ = _args[7];
lean_object* v___x_4103_ = _args[8];
lean_object* v_is_4104_ = _args[9];
lean_object* v___x_4105_ = _args[10];
lean_object* v___x_4106_ = _args[11];
lean_object* v___x_4107_ = _args[12];
lean_object* v___x_4108_ = _args[13];
lean_object* v___x_4109_ = _args[14];
lean_object* v___x_4110_ = _args[15];
lean_object* v_heq_4111_ = _args[16];
lean_object* v_val_4112_ = _args[17];
lean_object* v___x_4113_ = _args[18];
lean_object* v_declName_4114_ = _args[19];
lean_object* v_levelParams_4115_ = _args[20];
lean_object* v___x_4116_ = _args[21];
lean_object* v___x_4117_ = _args[22];
lean_object* v_numParams_4118_ = _args[23];
lean_object* v___x_4119_ = _args[24];
lean_object* v_motive_4120_ = _args[25];
lean_object* v___y_4121_ = _args[26];
lean_object* v___y_4122_ = _args[27];
lean_object* v___y_4123_ = _args[28];
lean_object* v___y_4124_ = _args[29];
lean_object* v___y_4125_ = _args[30];
_start:
{
uint8_t v___x_16683__boxed_4126_; uint8_t v___x_16684__boxed_4127_; uint8_t v___x_16685__boxed_4128_; lean_object* v_res_4129_; 
v___x_16683__boxed_4126_ = lean_unbox(v___x_4101_);
v___x_16684__boxed_4127_ = lean_unbox(v___x_4102_);
v___x_16685__boxed_4128_ = lean_unbox(v___x_4103_);
v_res_4129_ = l_Lean_mkCasesOnSameCtor___lam__6(v_ctors_4095_, v_tail_4096_, v_params_4097_, v_numIndices_4098_, v___x_4099_, v___x_4100_, v___x_16683__boxed_4126_, v___x_16684__boxed_4127_, v___x_16685__boxed_4128_, v_is_4104_, v___x_4105_, v___x_4106_, v___x_4107_, v___x_4108_, v___x_4109_, v___x_4110_, v_heq_4111_, v_val_4112_, v___x_4113_, v_declName_4114_, v_levelParams_4115_, v___x_4116_, v___x_4117_, v_numParams_4118_, v___x_4119_, v_motive_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_);
lean_dec(v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec(v___y_4122_);
lean_dec_ref(v___y_4121_);
return v_res_4129_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7(lean_object* v___x_4130_, lean_object* v___x_4131_, lean_object* v_is_4132_, lean_object* v_head_4133_, lean_object* v_ctors_4134_, lean_object* v_tail_4135_, lean_object* v_params_4136_, lean_object* v_numIndices_4137_, lean_object* v___x_4138_, lean_object* v___x_4139_, lean_object* v___x_4140_, lean_object* v___x_4141_, lean_object* v___x_4142_, lean_object* v_val_4143_, lean_object* v___x_4144_, lean_object* v_declName_4145_, lean_object* v_levelParams_4146_, lean_object* v___x_4147_, lean_object* v_numParams_4148_, lean_object* v___x_4149_, lean_object* v_heq_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_){
_start:
{
lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; uint8_t v___x_4163_; uint8_t v___x_4164_; uint8_t v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___f_4169_; lean_object* v___x_4170_; 
v___x_4156_ = lean_unsigned_to_nat(3u);
v___x_4157_ = lean_mk_empty_array_with_capacity(v___x_4156_);
lean_inc_ref(v___x_4130_);
v___x_4158_ = lean_array_push(v___x_4157_, v___x_4130_);
lean_inc_ref(v___x_4131_);
v___x_4159_ = lean_array_push(v___x_4158_, v___x_4131_);
lean_inc_ref(v_heq_4150_);
v___x_4160_ = lean_array_push(v___x_4159_, v_heq_4150_);
lean_inc_ref(v_is_4132_);
v___x_4161_ = l_Array_append___redArg(v_is_4132_, v___x_4160_);
lean_dec_ref(v___x_4160_);
v___x_4162_ = l_Lean_mkSort(v_head_4133_);
v___x_4163_ = 0;
v___x_4164_ = 1;
v___x_4165_ = 1;
v___x_4166_ = lean_box(v___x_4163_);
v___x_4167_ = lean_box(v___x_4164_);
v___x_4168_ = lean_box(v___x_4165_);
lean_inc_ref(v___x_4161_);
v___f_4169_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__6___boxed), 31, 25);
lean_closure_set(v___f_4169_, 0, v_ctors_4134_);
lean_closure_set(v___f_4169_, 1, v_tail_4135_);
lean_closure_set(v___f_4169_, 2, v_params_4136_);
lean_closure_set(v___f_4169_, 3, v_numIndices_4137_);
lean_closure_set(v___f_4169_, 4, v___x_4138_);
lean_closure_set(v___f_4169_, 5, v___x_4161_);
lean_closure_set(v___f_4169_, 6, v___x_4166_);
lean_closure_set(v___f_4169_, 7, v___x_4167_);
lean_closure_set(v___f_4169_, 8, v___x_4168_);
lean_closure_set(v___f_4169_, 9, v_is_4132_);
lean_closure_set(v___f_4169_, 10, v___x_4131_);
lean_closure_set(v___f_4169_, 11, v___x_4130_);
lean_closure_set(v___f_4169_, 12, v___x_4139_);
lean_closure_set(v___f_4169_, 13, v___x_4140_);
lean_closure_set(v___f_4169_, 14, v___x_4141_);
lean_closure_set(v___f_4169_, 15, v___x_4142_);
lean_closure_set(v___f_4169_, 16, v_heq_4150_);
lean_closure_set(v___f_4169_, 17, v_val_4143_);
lean_closure_set(v___f_4169_, 18, v___x_4144_);
lean_closure_set(v___f_4169_, 19, v_declName_4145_);
lean_closure_set(v___f_4169_, 20, v_levelParams_4146_);
lean_closure_set(v___f_4169_, 21, v___x_4156_);
lean_closure_set(v___f_4169_, 22, v___x_4147_);
lean_closure_set(v___f_4169_, 23, v_numParams_4148_);
lean_closure_set(v___f_4169_, 24, v___x_4149_);
v___x_4170_ = l_Lean_Meta_mkForallFVars(v___x_4161_, v___x_4162_, v___x_4163_, v___x_4164_, v___x_4164_, v___x_4165_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_);
lean_dec_ref(v___x_4161_);
if (lean_obj_tag(v___x_4170_) == 0)
{
lean_object* v_a_4171_; lean_object* v___x_4172_; uint8_t v___x_4173_; lean_object* v___x_4174_; 
v_a_4171_ = lean_ctor_get(v___x_4170_, 0);
lean_inc(v_a_4171_);
lean_dec_ref_known(v___x_4170_, 1);
v___x_4172_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__3___closed__1));
v___x_4173_ = 0;
v___x_4174_ = l_Lean_Meta_withLocalDecl___at___00Lean_mkCasesOnSameCtorHet_spec__9___redArg(v___x_4172_, v___x_4165_, v_a_4171_, v___f_4169_, v___x_4173_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_);
return v___x_4174_;
}
else
{
lean_object* v_a_4175_; lean_object* v___x_4177_; uint8_t v_isShared_4178_; uint8_t v_isSharedCheck_4182_; 
lean_dec_ref(v___f_4169_);
v_a_4175_ = lean_ctor_get(v___x_4170_, 0);
v_isSharedCheck_4182_ = !lean_is_exclusive(v___x_4170_);
if (v_isSharedCheck_4182_ == 0)
{
v___x_4177_ = v___x_4170_;
v_isShared_4178_ = v_isSharedCheck_4182_;
goto v_resetjp_4176_;
}
else
{
lean_inc(v_a_4175_);
lean_dec(v___x_4170_);
v___x_4177_ = lean_box(0);
v_isShared_4178_ = v_isSharedCheck_4182_;
goto v_resetjp_4176_;
}
v_resetjp_4176_:
{
lean_object* v___x_4180_; 
if (v_isShared_4178_ == 0)
{
v___x_4180_ = v___x_4177_;
goto v_reusejp_4179_;
}
else
{
lean_object* v_reuseFailAlloc_4181_; 
v_reuseFailAlloc_4181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4181_, 0, v_a_4175_);
v___x_4180_ = v_reuseFailAlloc_4181_;
goto v_reusejp_4179_;
}
v_reusejp_4179_:
{
return v___x_4180_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__7___boxed(lean_object** _args){
lean_object* v___x_4183_ = _args[0];
lean_object* v___x_4184_ = _args[1];
lean_object* v_is_4185_ = _args[2];
lean_object* v_head_4186_ = _args[3];
lean_object* v_ctors_4187_ = _args[4];
lean_object* v_tail_4188_ = _args[5];
lean_object* v_params_4189_ = _args[6];
lean_object* v_numIndices_4190_ = _args[7];
lean_object* v___x_4191_ = _args[8];
lean_object* v___x_4192_ = _args[9];
lean_object* v___x_4193_ = _args[10];
lean_object* v___x_4194_ = _args[11];
lean_object* v___x_4195_ = _args[12];
lean_object* v_val_4196_ = _args[13];
lean_object* v___x_4197_ = _args[14];
lean_object* v_declName_4198_ = _args[15];
lean_object* v_levelParams_4199_ = _args[16];
lean_object* v___x_4200_ = _args[17];
lean_object* v_numParams_4201_ = _args[18];
lean_object* v___x_4202_ = _args[19];
lean_object* v_heq_4203_ = _args[20];
lean_object* v___y_4204_ = _args[21];
lean_object* v___y_4205_ = _args[22];
lean_object* v___y_4206_ = _args[23];
lean_object* v___y_4207_ = _args[24];
lean_object* v___y_4208_ = _args[25];
_start:
{
lean_object* v_res_4209_; 
v_res_4209_ = l_Lean_mkCasesOnSameCtor___lam__7(v___x_4183_, v___x_4184_, v_is_4185_, v_head_4186_, v_ctors_4187_, v_tail_4188_, v_params_4189_, v_numIndices_4190_, v___x_4191_, v___x_4192_, v___x_4193_, v___x_4194_, v___x_4195_, v_val_4196_, v___x_4197_, v_declName_4198_, v_levelParams_4199_, v___x_4200_, v_numParams_4201_, v___x_4202_, v_heq_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_);
lean_dec(v___y_4207_);
lean_dec_ref(v___y_4206_);
lean_dec(v___y_4205_);
lean_dec_ref(v___y_4204_);
return v_res_4209_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8(lean_object* v___x_4210_, lean_object* v_x1_4211_, lean_object* v_indName_4212_, lean_object* v_tail_4213_, lean_object* v_params_4214_, lean_object* v_is_4215_, lean_object* v___x_4216_, lean_object* v_head_4217_, lean_object* v_ctors_4218_, lean_object* v_numIndices_4219_, lean_object* v___x_4220_, lean_object* v___x_4221_, lean_object* v_val_4222_, lean_object* v_declName_4223_, lean_object* v_levelParams_4224_, lean_object* v_numParams_4225_, lean_object* v___x_4226_, lean_object* v_x2_4227_, lean_object* v_x_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_){
_start:
{
lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; lean_object* v___f_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; 
v___x_4234_ = lean_unsigned_to_nat(0u);
v___x_4235_ = lean_array_get_borrowed(v___x_4210_, v_x1_4211_, v___x_4234_);
v___x_4236_ = lean_array_get_borrowed(v___x_4210_, v_x2_4227_, v___x_4234_);
v___x_4237_ = l_Lean_mkCtorIdxName(v_indName_4212_);
lean_inc(v_tail_4213_);
v___x_4238_ = l_Lean_mkConst(v___x_4237_, v_tail_4213_);
lean_inc_ref(v_params_4214_);
v___x_4239_ = l_Array_append___redArg(v_params_4214_, v_is_4215_);
v___x_4240_ = lean_mk_empty_array_with_capacity(v___x_4216_);
lean_inc_n(v___x_4235_, 2);
lean_inc_ref_n(v___x_4240_, 2);
v___x_4241_ = lean_array_push(v___x_4240_, v___x_4235_);
lean_inc_ref(v___x_4239_);
v___x_4242_ = l_Array_append___redArg(v___x_4239_, v___x_4241_);
lean_inc_ref(v___x_4238_);
v___x_4243_ = l_Lean_mkAppN(v___x_4238_, v___x_4242_);
lean_dec_ref(v___x_4242_);
lean_inc_n(v___x_4236_, 2);
v___x_4244_ = lean_array_push(v___x_4240_, v___x_4236_);
lean_inc_ref(v___x_4244_);
v___f_4245_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__7___boxed), 26, 20);
lean_closure_set(v___f_4245_, 0, v___x_4235_);
lean_closure_set(v___f_4245_, 1, v___x_4236_);
lean_closure_set(v___f_4245_, 2, v_is_4215_);
lean_closure_set(v___f_4245_, 3, v_head_4217_);
lean_closure_set(v___f_4245_, 4, v_ctors_4218_);
lean_closure_set(v___f_4245_, 5, v_tail_4213_);
lean_closure_set(v___f_4245_, 6, v_params_4214_);
lean_closure_set(v___f_4245_, 7, v_numIndices_4219_);
lean_closure_set(v___f_4245_, 8, v___x_4216_);
lean_closure_set(v___f_4245_, 9, v___x_4220_);
lean_closure_set(v___f_4245_, 10, v___x_4221_);
lean_closure_set(v___f_4245_, 11, v___x_4241_);
lean_closure_set(v___f_4245_, 12, v___x_4244_);
lean_closure_set(v___f_4245_, 13, v_val_4222_);
lean_closure_set(v___f_4245_, 14, v___x_4240_);
lean_closure_set(v___f_4245_, 15, v_declName_4223_);
lean_closure_set(v___f_4245_, 16, v_levelParams_4224_);
lean_closure_set(v___f_4245_, 17, v___x_4234_);
lean_closure_set(v___f_4245_, 18, v_numParams_4225_);
lean_closure_set(v___f_4245_, 19, v___x_4226_);
v___x_4246_ = l_Array_append___redArg(v___x_4239_, v___x_4244_);
lean_dec_ref(v___x_4244_);
v___x_4247_ = l_Lean_mkAppN(v___x_4238_, v___x_4246_);
lean_dec_ref(v___x_4246_);
v___x_4248_ = l_Lean_Meta_mkEq(v___x_4243_, v___x_4247_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_);
if (lean_obj_tag(v___x_4248_) == 0)
{
lean_object* v_a_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; 
v_a_4249_ = lean_ctor_get(v___x_4248_, 0);
lean_inc(v_a_4249_);
lean_dec_ref_known(v___x_4248_, 1);
v___x_4250_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtorHet_spec__6___redArg___closed__1));
v___x_4251_ = l_Lean_Meta_withLocalDeclD___at___00Lean_mkCasesOnSameCtorHet_spec__5___redArg(v___x_4250_, v_a_4249_, v___f_4245_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_);
return v___x_4251_;
}
else
{
lean_object* v_a_4252_; lean_object* v___x_4254_; uint8_t v_isShared_4255_; uint8_t v_isSharedCheck_4259_; 
lean_dec_ref(v___f_4245_);
v_a_4252_ = lean_ctor_get(v___x_4248_, 0);
v_isSharedCheck_4259_ = !lean_is_exclusive(v___x_4248_);
if (v_isSharedCheck_4259_ == 0)
{
v___x_4254_ = v___x_4248_;
v_isShared_4255_ = v_isSharedCheck_4259_;
goto v_resetjp_4253_;
}
else
{
lean_inc(v_a_4252_);
lean_dec(v___x_4248_);
v___x_4254_ = lean_box(0);
v_isShared_4255_ = v_isSharedCheck_4259_;
goto v_resetjp_4253_;
}
v_resetjp_4253_:
{
lean_object* v___x_4257_; 
if (v_isShared_4255_ == 0)
{
v___x_4257_ = v___x_4254_;
goto v_reusejp_4256_;
}
else
{
lean_object* v_reuseFailAlloc_4258_; 
v_reuseFailAlloc_4258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4258_, 0, v_a_4252_);
v___x_4257_ = v_reuseFailAlloc_4258_;
goto v_reusejp_4256_;
}
v_reusejp_4256_:
{
return v___x_4257_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__8___boxed(lean_object** _args){
lean_object* v___x_4260_ = _args[0];
lean_object* v_x1_4261_ = _args[1];
lean_object* v_indName_4262_ = _args[2];
lean_object* v_tail_4263_ = _args[3];
lean_object* v_params_4264_ = _args[4];
lean_object* v_is_4265_ = _args[5];
lean_object* v___x_4266_ = _args[6];
lean_object* v_head_4267_ = _args[7];
lean_object* v_ctors_4268_ = _args[8];
lean_object* v_numIndices_4269_ = _args[9];
lean_object* v___x_4270_ = _args[10];
lean_object* v___x_4271_ = _args[11];
lean_object* v_val_4272_ = _args[12];
lean_object* v_declName_4273_ = _args[13];
lean_object* v_levelParams_4274_ = _args[14];
lean_object* v_numParams_4275_ = _args[15];
lean_object* v___x_4276_ = _args[16];
lean_object* v_x2_4277_ = _args[17];
lean_object* v_x_4278_ = _args[18];
lean_object* v___y_4279_ = _args[19];
lean_object* v___y_4280_ = _args[20];
lean_object* v___y_4281_ = _args[21];
lean_object* v___y_4282_ = _args[22];
lean_object* v___y_4283_ = _args[23];
_start:
{
lean_object* v_res_4284_; 
v_res_4284_ = l_Lean_mkCasesOnSameCtor___lam__8(v___x_4260_, v_x1_4261_, v_indName_4262_, v_tail_4263_, v_params_4264_, v_is_4265_, v___x_4266_, v_head_4267_, v_ctors_4268_, v_numIndices_4269_, v___x_4270_, v___x_4271_, v_val_4272_, v_declName_4273_, v_levelParams_4274_, v_numParams_4275_, v___x_4276_, v_x2_4277_, v_x_4278_, v___y_4279_, v___y_4280_, v___y_4281_, v___y_4282_);
lean_dec(v___y_4282_);
lean_dec_ref(v___y_4281_);
lean_dec(v___y_4280_);
lean_dec_ref(v___y_4279_);
lean_dec_ref(v_x_4278_);
lean_dec_ref(v_x2_4277_);
lean_dec_ref(v_x1_4261_);
lean_dec_ref(v___x_4260_);
return v_res_4284_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9(lean_object* v___x_4285_, lean_object* v_indName_4286_, lean_object* v_tail_4287_, lean_object* v_params_4288_, lean_object* v_is_4289_, lean_object* v___x_4290_, lean_object* v_head_4291_, lean_object* v_ctors_4292_, lean_object* v_numIndices_4293_, lean_object* v___x_4294_, lean_object* v___x_4295_, lean_object* v_val_4296_, lean_object* v_declName_4297_, lean_object* v_levelParams_4298_, lean_object* v_numParams_4299_, lean_object* v___x_4300_, lean_object* v_t_4301_, lean_object* v___x_4302_, lean_object* v_x1_4303_, lean_object* v_x_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_){
_start:
{
lean_object* v___f_4310_; uint8_t v___x_4311_; lean_object* v___x_4312_; 
v___f_4310_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__8___boxed), 24, 17);
lean_closure_set(v___f_4310_, 0, v___x_4285_);
lean_closure_set(v___f_4310_, 1, v_x1_4303_);
lean_closure_set(v___f_4310_, 2, v_indName_4286_);
lean_closure_set(v___f_4310_, 3, v_tail_4287_);
lean_closure_set(v___f_4310_, 4, v_params_4288_);
lean_closure_set(v___f_4310_, 5, v_is_4289_);
lean_closure_set(v___f_4310_, 6, v___x_4290_);
lean_closure_set(v___f_4310_, 7, v_head_4291_);
lean_closure_set(v___f_4310_, 8, v_ctors_4292_);
lean_closure_set(v___f_4310_, 9, v_numIndices_4293_);
lean_closure_set(v___f_4310_, 10, v___x_4294_);
lean_closure_set(v___f_4310_, 11, v___x_4295_);
lean_closure_set(v___f_4310_, 12, v_val_4296_);
lean_closure_set(v___f_4310_, 13, v_declName_4297_);
lean_closure_set(v___f_4310_, 14, v_levelParams_4298_);
lean_closure_set(v___f_4310_, 15, v_numParams_4299_);
lean_closure_set(v___f_4310_, 16, v___x_4300_);
v___x_4311_ = 0;
v___x_4312_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_t_4301_, v___x_4302_, v___f_4310_, v___x_4311_, v___x_4311_, v___y_4305_, v___y_4306_, v___y_4307_, v___y_4308_);
return v___x_4312_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__9___boxed(lean_object** _args){
lean_object* v___x_4313_ = _args[0];
lean_object* v_indName_4314_ = _args[1];
lean_object* v_tail_4315_ = _args[2];
lean_object* v_params_4316_ = _args[3];
lean_object* v_is_4317_ = _args[4];
lean_object* v___x_4318_ = _args[5];
lean_object* v_head_4319_ = _args[6];
lean_object* v_ctors_4320_ = _args[7];
lean_object* v_numIndices_4321_ = _args[8];
lean_object* v___x_4322_ = _args[9];
lean_object* v___x_4323_ = _args[10];
lean_object* v_val_4324_ = _args[11];
lean_object* v_declName_4325_ = _args[12];
lean_object* v_levelParams_4326_ = _args[13];
lean_object* v_numParams_4327_ = _args[14];
lean_object* v___x_4328_ = _args[15];
lean_object* v_t_4329_ = _args[16];
lean_object* v___x_4330_ = _args[17];
lean_object* v_x1_4331_ = _args[18];
lean_object* v_x_4332_ = _args[19];
lean_object* v___y_4333_ = _args[20];
lean_object* v___y_4334_ = _args[21];
lean_object* v___y_4335_ = _args[22];
lean_object* v___y_4336_ = _args[23];
lean_object* v___y_4337_ = _args[24];
_start:
{
lean_object* v_res_4338_; 
v_res_4338_ = l_Lean_mkCasesOnSameCtor___lam__9(v___x_4313_, v_indName_4314_, v_tail_4315_, v_params_4316_, v_is_4317_, v___x_4318_, v_head_4319_, v_ctors_4320_, v_numIndices_4321_, v___x_4322_, v___x_4323_, v_val_4324_, v_declName_4325_, v_levelParams_4326_, v_numParams_4327_, v___x_4328_, v_t_4329_, v___x_4330_, v_x1_4331_, v_x_4332_, v___y_4333_, v___y_4334_, v___y_4335_, v___y_4336_);
lean_dec(v___y_4336_);
lean_dec_ref(v___y_4335_);
lean_dec(v___y_4334_);
lean_dec_ref(v___y_4333_);
lean_dec_ref(v_x_4332_);
return v_res_4338_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10(lean_object* v___x_4339_, lean_object* v_indName_4340_, lean_object* v_tail_4341_, lean_object* v_params_4342_, lean_object* v_head_4343_, lean_object* v_ctors_4344_, lean_object* v_numIndices_4345_, lean_object* v___x_4346_, lean_object* v___x_4347_, lean_object* v_val_4348_, lean_object* v_declName_4349_, lean_object* v_levelParams_4350_, lean_object* v_numParams_4351_, lean_object* v___x_4352_, lean_object* v_is_4353_, lean_object* v_t_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_){
_start:
{
lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___f_4362_; uint8_t v___x_4363_; lean_object* v___x_4364_; 
v___x_4360_ = lean_unsigned_to_nat(1u);
v___x_4361_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___lam__6___closed__0));
lean_inc_ref(v_t_4354_);
v___f_4362_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__9___boxed), 25, 18);
lean_closure_set(v___f_4362_, 0, v___x_4339_);
lean_closure_set(v___f_4362_, 1, v_indName_4340_);
lean_closure_set(v___f_4362_, 2, v_tail_4341_);
lean_closure_set(v___f_4362_, 3, v_params_4342_);
lean_closure_set(v___f_4362_, 4, v_is_4353_);
lean_closure_set(v___f_4362_, 5, v___x_4360_);
lean_closure_set(v___f_4362_, 6, v_head_4343_);
lean_closure_set(v___f_4362_, 7, v_ctors_4344_);
lean_closure_set(v___f_4362_, 8, v_numIndices_4345_);
lean_closure_set(v___f_4362_, 9, v___x_4346_);
lean_closure_set(v___f_4362_, 10, v___x_4347_);
lean_closure_set(v___f_4362_, 11, v_val_4348_);
lean_closure_set(v___f_4362_, 12, v_declName_4349_);
lean_closure_set(v___f_4362_, 13, v_levelParams_4350_);
lean_closure_set(v___f_4362_, 14, v_numParams_4351_);
lean_closure_set(v___f_4362_, 15, v___x_4352_);
lean_closure_set(v___f_4362_, 16, v_t_4354_);
lean_closure_set(v___f_4362_, 17, v___x_4361_);
v___x_4363_ = 0;
v___x_4364_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_t_4354_, v___x_4361_, v___f_4362_, v___x_4363_, v___x_4363_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_);
return v___x_4364_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__10___boxed(lean_object** _args){
lean_object* v___x_4365_ = _args[0];
lean_object* v_indName_4366_ = _args[1];
lean_object* v_tail_4367_ = _args[2];
lean_object* v_params_4368_ = _args[3];
lean_object* v_head_4369_ = _args[4];
lean_object* v_ctors_4370_ = _args[5];
lean_object* v_numIndices_4371_ = _args[6];
lean_object* v___x_4372_ = _args[7];
lean_object* v___x_4373_ = _args[8];
lean_object* v_val_4374_ = _args[9];
lean_object* v_declName_4375_ = _args[10];
lean_object* v_levelParams_4376_ = _args[11];
lean_object* v_numParams_4377_ = _args[12];
lean_object* v___x_4378_ = _args[13];
lean_object* v_is_4379_ = _args[14];
lean_object* v_t_4380_ = _args[15];
lean_object* v___y_4381_ = _args[16];
lean_object* v___y_4382_ = _args[17];
lean_object* v___y_4383_ = _args[18];
lean_object* v___y_4384_ = _args[19];
lean_object* v___y_4385_ = _args[20];
_start:
{
lean_object* v_res_4386_; 
v_res_4386_ = l_Lean_mkCasesOnSameCtor___lam__10(v___x_4365_, v_indName_4366_, v_tail_4367_, v_params_4368_, v_head_4369_, v_ctors_4370_, v_numIndices_4371_, v___x_4372_, v___x_4373_, v_val_4374_, v_declName_4375_, v_levelParams_4376_, v_numParams_4377_, v___x_4378_, v_is_4379_, v_t_4380_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
lean_dec(v___y_4384_);
lean_dec_ref(v___y_4383_);
lean_dec(v___y_4382_);
lean_dec_ref(v___y_4381_);
return v_res_4386_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11(lean_object* v___x_4387_, lean_object* v_indName_4388_, lean_object* v_tail_4389_, lean_object* v_head_4390_, lean_object* v_ctors_4391_, lean_object* v_numIndices_4392_, lean_object* v___x_4393_, lean_object* v___x_4394_, lean_object* v_val_4395_, lean_object* v_declName_4396_, lean_object* v_levelParams_4397_, lean_object* v_numParams_4398_, lean_object* v_params_4399_, lean_object* v_t_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_){
_start:
{
lean_object* v___x_4406_; lean_object* v___f_4407_; lean_object* v___x_4408_; uint8_t v___x_4409_; lean_object* v___x_4410_; 
v___x_4406_ = l_Lean_Expr_bindingBody_x21(v_t_4400_);
lean_inc_ref(v___x_4406_);
lean_inc(v_numIndices_4392_);
v___f_4407_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__10___boxed), 21, 14);
lean_closure_set(v___f_4407_, 0, v___x_4387_);
lean_closure_set(v___f_4407_, 1, v_indName_4388_);
lean_closure_set(v___f_4407_, 2, v_tail_4389_);
lean_closure_set(v___f_4407_, 3, v_params_4399_);
lean_closure_set(v___f_4407_, 4, v_head_4390_);
lean_closure_set(v___f_4407_, 5, v_ctors_4391_);
lean_closure_set(v___f_4407_, 6, v_numIndices_4392_);
lean_closure_set(v___f_4407_, 7, v___x_4393_);
lean_closure_set(v___f_4407_, 8, v___x_4394_);
lean_closure_set(v___f_4407_, 9, v_val_4395_);
lean_closure_set(v___f_4407_, 10, v_declName_4396_);
lean_closure_set(v___f_4407_, 11, v_levelParams_4397_);
lean_closure_set(v___f_4407_, 12, v_numParams_4398_);
lean_closure_set(v___f_4407_, 13, v___x_4406_);
v___x_4408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4408_, 0, v_numIndices_4392_);
v___x_4409_ = 0;
v___x_4410_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v___x_4406_, v___x_4408_, v___f_4407_, v___x_4409_, v___x_4409_, v___y_4401_, v___y_4402_, v___y_4403_, v___y_4404_);
return v___x_4410_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___lam__11___boxed(lean_object** _args){
lean_object* v___x_4411_ = _args[0];
lean_object* v_indName_4412_ = _args[1];
lean_object* v_tail_4413_ = _args[2];
lean_object* v_head_4414_ = _args[3];
lean_object* v_ctors_4415_ = _args[4];
lean_object* v_numIndices_4416_ = _args[5];
lean_object* v___x_4417_ = _args[6];
lean_object* v___x_4418_ = _args[7];
lean_object* v_val_4419_ = _args[8];
lean_object* v_declName_4420_ = _args[9];
lean_object* v_levelParams_4421_ = _args[10];
lean_object* v_numParams_4422_ = _args[11];
lean_object* v_params_4423_ = _args[12];
lean_object* v_t_4424_ = _args[13];
lean_object* v___y_4425_ = _args[14];
lean_object* v___y_4426_ = _args[15];
lean_object* v___y_4427_ = _args[16];
lean_object* v___y_4428_ = _args[17];
lean_object* v___y_4429_ = _args[18];
_start:
{
lean_object* v_res_4430_; 
v_res_4430_ = l_Lean_mkCasesOnSameCtor___lam__11(v___x_4411_, v_indName_4412_, v_tail_4413_, v_head_4414_, v_ctors_4415_, v_numIndices_4416_, v___x_4417_, v___x_4418_, v_val_4419_, v_declName_4420_, v_levelParams_4421_, v_numParams_4422_, v_params_4423_, v_t_4424_, v___y_4425_, v___y_4426_, v___y_4427_, v___y_4428_);
lean_dec(v___y_4428_);
lean_dec_ref(v___y_4427_);
lean_dec(v___y_4426_);
lean_dec_ref(v___y_4425_);
lean_dec_ref(v_t_4424_);
return v_res_4430_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___closed__3(void){
_start:
{
lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; 
v___x_4435_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__2));
v___x_4436_ = lean_unsigned_to_nat(58u);
v___x_4437_ = lean_unsigned_to_nat(142u);
v___x_4438_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__2));
v___x_4439_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_4440_ = l_mkPanicMessageWithDecl(v___x_4439_, v___x_4438_, v___x_4437_, v___x_4436_, v___x_4435_);
return v___x_4440_;
}
}
static lean_object* _init_l_Lean_mkCasesOnSameCtor___closed__4(void){
_start:
{
lean_object* v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; lean_object* v___x_4446_; 
v___x_4441_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__4));
v___x_4442_ = lean_unsigned_to_nat(60u);
v___x_4443_ = lean_unsigned_to_nat(136u);
v___x_4444_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__2));
v___x_4445_ = ((lean_object*)(l_Lean_mkCasesOnSameCtorHet___closed__0));
v___x_4446_ = l_mkPanicMessageWithDecl(v___x_4445_, v___x_4444_, v___x_4443_, v___x_4442_, v___x_4441_);
return v___x_4446_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor(lean_object* v_declName_4447_, lean_object* v_indName_4448_, lean_object* v_a_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_){
_start:
{
lean_object* v___x_4454_; lean_object* v___x_4455_; 
v___x_4454_ = l_Lean_instInhabitedExpr;
lean_inc(v_indName_4448_);
v___x_4455_ = l_Lean_getConstInfo___at___00Lean_mkCasesOnSameCtorHet_spec__0(v_indName_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_4455_) == 0)
{
lean_object* v_a_4456_; 
v_a_4456_ = lean_ctor_get(v___x_4455_, 0);
lean_inc(v_a_4456_);
lean_dec_ref_known(v___x_4455_, 1);
if (lean_obj_tag(v_a_4456_) == 5)
{
lean_object* v_val_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; 
v_val_4457_ = lean_ctor_get(v_a_4456_, 0);
lean_inc_ref(v_val_4457_);
lean_dec_ref_known(v_a_4456_, 1);
v___x_4458_ = ((lean_object*)(l_Lean_mkCasesOnSameCtor___closed__1));
lean_inc(v_declName_4447_);
v___x_4459_ = l_Lean_Name_append(v_declName_4447_, v___x_4458_);
lean_inc(v_indName_4448_);
lean_inc(v___x_4459_);
v___x_4460_ = l_Lean_mkCasesOnSameCtorHet(v___x_4459_, v_indName_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_4460_) == 0)
{
lean_object* v___x_4462_; uint8_t v_isShared_4463_; uint8_t v_isSharedCheck_4492_; 
v_isSharedCheck_4492_ = !lean_is_exclusive(v___x_4460_);
if (v_isSharedCheck_4492_ == 0)
{
lean_object* v_unused_4493_; 
v_unused_4493_ = lean_ctor_get(v___x_4460_, 0);
lean_dec(v_unused_4493_);
v___x_4462_ = v___x_4460_;
v_isShared_4463_ = v_isSharedCheck_4492_;
goto v_resetjp_4461_;
}
else
{
lean_dec(v___x_4460_);
v___x_4462_ = lean_box(0);
v_isShared_4463_ = v_isSharedCheck_4492_;
goto v_resetjp_4461_;
}
v_resetjp_4461_:
{
lean_object* v___x_4464_; lean_object* v___x_4465_; 
lean_inc(v_indName_4448_);
v___x_4464_ = l_Lean_mkCasesOnName(v_indName_4448_);
v___x_4465_ = l_Lean_getConstVal___at___00Lean_mkCasesOnSameCtorHet_spec__1(v___x_4464_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
if (lean_obj_tag(v___x_4465_) == 0)
{
lean_object* v_a_4466_; lean_object* v_levelParams_4467_; lean_object* v_type_4468_; lean_object* v___x_4469_; lean_object* v___x_4470_; 
v_a_4466_ = lean_ctor_get(v___x_4465_, 0);
lean_inc(v_a_4466_);
lean_dec_ref_known(v___x_4465_, 1);
v_levelParams_4467_ = lean_ctor_get(v_a_4466_, 1);
lean_inc_n(v_levelParams_4467_, 2);
v_type_4468_ = lean_ctor_get(v_a_4466_, 2);
lean_inc_ref(v_type_4468_);
lean_dec(v_a_4466_);
v___x_4469_ = lean_box(0);
v___x_4470_ = l_List_mapTR_loop___at___00Lean_mkCasesOnSameCtorHet_spec__2(v_levelParams_4467_, v___x_4469_);
if (lean_obj_tag(v___x_4470_) == 0)
{
lean_object* v___x_4471_; lean_object* v___x_4472_; 
lean_dec_ref(v_type_4468_);
lean_dec(v_levelParams_4467_);
lean_del_object(v___x_4462_);
lean_dec(v___x_4459_);
lean_dec_ref(v_val_4457_);
lean_dec(v_indName_4448_);
lean_dec(v_declName_4447_);
v___x_4471_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___closed__3, &l_Lean_mkCasesOnSameCtor___closed__3_once, _init_l_Lean_mkCasesOnSameCtor___closed__3);
v___x_4472_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3(v___x_4471_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
return v___x_4472_;
}
else
{
lean_object* v_head_4473_; lean_object* v_tail_4474_; lean_object* v_numParams_4475_; lean_object* v_numIndices_4476_; lean_object* v_ctors_4477_; lean_object* v___f_4478_; lean_object* v___x_4480_; 
v_head_4473_ = lean_ctor_get(v___x_4470_, 0);
lean_inc(v_head_4473_);
v_tail_4474_ = lean_ctor_get(v___x_4470_, 1);
lean_inc(v_tail_4474_);
v_numParams_4475_ = lean_ctor_get(v_val_4457_, 1);
lean_inc_n(v_numParams_4475_, 2);
v_numIndices_4476_ = lean_ctor_get(v_val_4457_, 2);
lean_inc(v_numIndices_4476_);
v_ctors_4477_ = lean_ctor_get(v_val_4457_, 4);
lean_inc(v_ctors_4477_);
v___f_4478_ = lean_alloc_closure((void*)(l_Lean_mkCasesOnSameCtor___lam__11___boxed), 19, 12);
lean_closure_set(v___f_4478_, 0, v___x_4454_);
lean_closure_set(v___f_4478_, 1, v_indName_4448_);
lean_closure_set(v___f_4478_, 2, v_tail_4474_);
lean_closure_set(v___f_4478_, 3, v_head_4473_);
lean_closure_set(v___f_4478_, 4, v_ctors_4477_);
lean_closure_set(v___f_4478_, 5, v_numIndices_4476_);
lean_closure_set(v___f_4478_, 6, v___x_4459_);
lean_closure_set(v___f_4478_, 7, v___x_4470_);
lean_closure_set(v___f_4478_, 8, v_val_4457_);
lean_closure_set(v___f_4478_, 9, v_declName_4447_);
lean_closure_set(v___f_4478_, 10, v_levelParams_4467_);
lean_closure_set(v___f_4478_, 11, v_numParams_4475_);
if (v_isShared_4463_ == 0)
{
lean_ctor_set_tag(v___x_4462_, 1);
lean_ctor_set(v___x_4462_, 0, v_numParams_4475_);
v___x_4480_ = v___x_4462_;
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
v___x_4482_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_mkCasesOnSameCtorHet_spec__10___redArg(v_type_4468_, v___x_4480_, v___f_4478_, v___x_4481_, v___x_4481_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
return v___x_4482_;
}
}
}
else
{
lean_object* v_a_4484_; lean_object* v___x_4486_; uint8_t v_isShared_4487_; uint8_t v_isSharedCheck_4491_; 
lean_del_object(v___x_4462_);
lean_dec(v___x_4459_);
lean_dec_ref(v_val_4457_);
lean_dec(v_indName_4448_);
lean_dec(v_declName_4447_);
v_a_4484_ = lean_ctor_get(v___x_4465_, 0);
v_isSharedCheck_4491_ = !lean_is_exclusive(v___x_4465_);
if (v_isSharedCheck_4491_ == 0)
{
v___x_4486_ = v___x_4465_;
v_isShared_4487_ = v_isSharedCheck_4491_;
goto v_resetjp_4485_;
}
else
{
lean_inc(v_a_4484_);
lean_dec(v___x_4465_);
v___x_4486_ = lean_box(0);
v_isShared_4487_ = v_isSharedCheck_4491_;
goto v_resetjp_4485_;
}
v_resetjp_4485_:
{
lean_object* v___x_4489_; 
if (v_isShared_4487_ == 0)
{
v___x_4489_ = v___x_4486_;
goto v_reusejp_4488_;
}
else
{
lean_object* v_reuseFailAlloc_4490_; 
v_reuseFailAlloc_4490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4490_, 0, v_a_4484_);
v___x_4489_ = v_reuseFailAlloc_4490_;
goto v_reusejp_4488_;
}
v_reusejp_4488_:
{
return v___x_4489_;
}
}
}
}
}
else
{
lean_dec(v___x_4459_);
lean_dec_ref(v_val_4457_);
lean_dec(v_indName_4448_);
lean_dec(v_declName_4447_);
return v___x_4460_;
}
}
else
{
lean_object* v___x_4494_; lean_object* v___x_4495_; 
lean_dec(v_a_4456_);
lean_dec(v_indName_4448_);
lean_dec(v_declName_4447_);
v___x_4494_ = lean_obj_once(&l_Lean_mkCasesOnSameCtor___closed__4, &l_Lean_mkCasesOnSameCtor___closed__4_once, _init_l_Lean_mkCasesOnSameCtor___closed__4);
v___x_4495_ = l_panic___at___00Lean_mkCasesOnSameCtorHet_spec__3(v___x_4494_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
return v___x_4495_;
}
}
else
{
lean_object* v_a_4496_; lean_object* v___x_4498_; uint8_t v_isShared_4499_; uint8_t v_isSharedCheck_4503_; 
lean_dec(v_indName_4448_);
lean_dec(v_declName_4447_);
v_a_4496_ = lean_ctor_get(v___x_4455_, 0);
v_isSharedCheck_4503_ = !lean_is_exclusive(v___x_4455_);
if (v_isSharedCheck_4503_ == 0)
{
v___x_4498_ = v___x_4455_;
v_isShared_4499_ = v_isSharedCheck_4503_;
goto v_resetjp_4497_;
}
else
{
lean_inc(v_a_4496_);
lean_dec(v___x_4455_);
v___x_4498_ = lean_box(0);
v_isShared_4499_ = v_isSharedCheck_4503_;
goto v_resetjp_4497_;
}
v_resetjp_4497_:
{
lean_object* v___x_4501_; 
if (v_isShared_4499_ == 0)
{
v___x_4501_ = v___x_4498_;
goto v_reusejp_4500_;
}
else
{
lean_object* v_reuseFailAlloc_4502_; 
v_reuseFailAlloc_4502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4502_, 0, v_a_4496_);
v___x_4501_ = v_reuseFailAlloc_4502_;
goto v_reusejp_4500_;
}
v_reusejp_4500_:
{
return v___x_4501_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCasesOnSameCtor___boxed(lean_object* v_declName_4504_, lean_object* v_indName_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_){
_start:
{
lean_object* v_res_4511_; 
v_res_4511_ = l_Lean_mkCasesOnSameCtor(v_declName_4504_, v_indName_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
lean_dec(v_a_4509_);
lean_dec_ref(v_a_4508_);
lean_dec(v_a_4507_);
lean_dec_ref(v_a_4506_);
return v_res_4511_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(lean_object* v_tail_4512_, lean_object* v_params_4513_, lean_object* v_motive_4514_, lean_object* v_as_4515_, size_t v_sz_4516_, size_t v_i_4517_, lean_object* v_bs_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_, lean_object* v___y_4522_){
_start:
{
lean_object* v___x_4524_; 
v___x_4524_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___redArg(v_tail_4512_, v_params_4513_, v_motive_4514_, v_sz_4516_, v_i_4517_, v_bs_4518_, v___y_4519_, v___y_4520_, v___y_4521_, v___y_4522_);
return v___x_4524_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0___boxed(lean_object* v_tail_4525_, lean_object* v_params_4526_, lean_object* v_motive_4527_, lean_object* v_as_4528_, lean_object* v_sz_4529_, lean_object* v_i_4530_, lean_object* v_bs_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_){
_start:
{
size_t v_sz_boxed_4537_; size_t v_i_boxed_4538_; lean_object* v_res_4539_; 
v_sz_boxed_4537_ = lean_unbox_usize(v_sz_4529_);
lean_dec(v_sz_4529_);
v_i_boxed_4538_ = lean_unbox_usize(v_i_4530_);
lean_dec(v_i_4530_);
v_res_4539_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__0(v_tail_4525_, v_params_4526_, v_motive_4527_, v_as_4528_, v_sz_boxed_4537_, v_i_boxed_4538_, v_bs_4531_, v___y_4532_, v___y_4533_, v___y_4534_, v___y_4535_);
lean_dec(v___y_4535_);
lean_dec_ref(v___y_4534_);
lean_dec(v___y_4533_);
lean_dec_ref(v___y_4532_);
lean_dec_ref(v_as_4528_);
lean_dec_ref(v_params_4526_);
return v_res_4539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(lean_object* v_tail_4540_, lean_object* v_params_4541_, lean_object* v_a_4542_, lean_object* v_snd_4543_, lean_object* v_alts_4544_, lean_object* v_as_4545_, size_t v_sz_4546_, size_t v_i_4547_, lean_object* v_bs_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_){
_start:
{
lean_object* v___x_4554_; 
v___x_4554_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___redArg(v_tail_4540_, v_params_4541_, v_a_4542_, v_snd_4543_, v_alts_4544_, v_sz_4546_, v_i_4547_, v_bs_4548_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_);
return v___x_4554_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2___boxed(lean_object* v_tail_4555_, lean_object* v_params_4556_, lean_object* v_a_4557_, lean_object* v_snd_4558_, lean_object* v_alts_4559_, lean_object* v_as_4560_, lean_object* v_sz_4561_, lean_object* v_i_4562_, lean_object* v_bs_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_){
_start:
{
size_t v_sz_boxed_4569_; size_t v_i_boxed_4570_; lean_object* v_res_4571_; 
v_sz_boxed_4569_ = lean_unbox_usize(v_sz_4561_);
lean_dec(v_sz_4561_);
v_i_boxed_4570_ = lean_unbox_usize(v_i_4562_);
lean_dec(v_i_4562_);
v_res_4571_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_mkCasesOnSameCtor_spec__2(v_tail_4555_, v_params_4556_, v_a_4557_, v_snd_4558_, v_alts_4559_, v_as_4560_, v_sz_boxed_4569_, v_i_boxed_4570_, v_bs_4563_, v___y_4564_, v___y_4565_, v___y_4566_, v___y_4567_);
lean_dec(v___y_4567_);
lean_dec_ref(v___y_4566_);
lean_dec(v___y_4565_);
lean_dec_ref(v___y_4564_);
lean_dec_ref(v_as_4560_);
lean_dec_ref(v_params_4556_);
return v_res_4571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(lean_object* v_matcherName_4572_, lean_object* v_info_4573_, lean_object* v___y_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_){
_start:
{
lean_object* v___x_4579_; 
v___x_4579_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___redArg(v_matcherName_4572_, v_info_4573_, v___y_4575_, v___y_4577_);
return v___x_4579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3___boxed(lean_object* v_matcherName_4580_, lean_object* v_info_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_){
_start:
{
lean_object* v_res_4587_; 
v_res_4587_ = l_Lean_Meta_Match_addMatcherInfo___at___00Lean_mkCasesOnSameCtor_spec__3(v_matcherName_4580_, v_info_4581_, v___y_4582_, v___y_4583_, v___y_4584_, v___y_4585_);
lean_dec(v___y_4585_);
lean_dec_ref(v___y_4584_);
lean_dec(v___y_4583_);
lean_dec_ref(v___y_4582_);
return v_res_4587_;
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
