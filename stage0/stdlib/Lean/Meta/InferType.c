// Lean compiler output
// Module: Lean.Meta.InferType
// Imports: public import Lean.Data.LBool public import Lean.Meta.Basic import Init.Data.Range.Polymorphic.Iterators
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Expr_looseBVarRange(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bvar___override(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_lift_loose_bvars(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object*, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instBEqProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object*);
lean_object* l_UInt64_ofNat___boxed(lean_object*);
lean_object* l_instHashableProd___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MonadStateCacheT_instMonad___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isBVar(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Lean_Meta_instBEqEtaStructMode_beq(uint8_t, uint8_t);
lean_object* lean_instantiate_level_mvars(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
uint8_t l_Lean_Meta_TransparencyMode_lt(uint8_t, uint8_t);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l_instMonadExceptOfEIO___redArg();
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Level_isAlwaysZero(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_mkLevelIMax_x27(lean_object*, lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
lean_object* l_Lean_FVarId_throwUnknown___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_MetavarContext_findDecl_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Core_instantiateTypeLevelParams___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_Meta_mkExprConfigCacheKey___redArg(lean_object*, lean_object*);
uint8_t lean_expr_equal_budgeted(lean_object*, lean_object*, size_t);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppRange(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Literal_type(lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_expr_consume_type_annotations(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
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
extern lean_object* l_Lean_Core_instMonadTraceCoreM;
lean_object* l_Lean_instMonadTraceOfMonadLift___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_Meta_TransparencyMode_toString(uint8_t);
lean_object* l_Lean_addTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Level_instantiateParams(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Bool_toLBool(uint8_t);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Core_instMonadRefCoreM;
extern lean_object* l_Lean_Core_instAddMessageContextCoreM;
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_throwInterruptException___redArg(lean_object*);
lean_object* l_Lean_Meta_instHashableExprConfigCacheKey___private__1___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_findEntry_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_erase___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_pure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfPure___redArg(lean_object*);
lean_object* l_Lean_Meta_forallTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Expr_isForall(lean_object*);
uint8_t l_Lean_Level_isNeverZero(lean_object*);
uint8_t l_Lean_Level_isZero(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_toleratesMistypedInstances(lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitBVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitBVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp_spec__6(lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__0_value;
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__1;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_ofNat___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__6_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__7 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__7_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__8 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__8_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__9 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__9_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__10 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__10_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__2 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__2_value;
static const lean_string_object l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Meta.InferType.0.Lean.Expr.instantiateBetaRevRange.visit"};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__1 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__1_value;
static const lean_string_object l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Meta.InferType"};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__3;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__4;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__5;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__6;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "application expected"};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__2 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__2_value;
static const lean_string_object l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateApp!Impl"};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__1 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__1_value;
static const lean_string_object l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Expr_instantiateBetaRevRange_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Expr_instantiateBetaRevRange_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_instantiateBetaRevRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Expr.instantiateBetaRevRange"};
static const lean_object* l_Lean_Expr_instantiateBetaRevRange___closed__0 = (const lean_object*)&l_Lean_Expr_instantiateBetaRevRange___closed__0_value;
static const lean_string_object l_Lean_Expr_instantiateBetaRevRange___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 42, .m_data = "assertion violation: stop ≤ args.size\n    "};
static const lean_object* l_Lean_Expr_instantiateBetaRevRange___closed__1 = (const lean_object*)&l_Lean_Expr_instantiateBetaRevRange___closed__1_value;
static lean_once_cell_t l_Lean_Expr_instantiateBetaRevRange___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_instantiateBetaRevRange___closed__2;
static lean_once_cell_t l_Lean_Expr_instantiateBetaRevRange___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_instantiateBetaRevRange___closed__3;
static lean_once_cell_t l_Lean_Expr_instantiateBetaRevRange___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Expr_instantiateBetaRevRange___closed__4;
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateBetaRevRange(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateBetaRevRange___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_throwFunctionExpected___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "function expected"};
static const lean_object* l_Lean_Meta_throwFunctionExpected___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_throwFunctionExpected___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_throwFunctionExpected___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_throwFunctionExpected___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_throwFunctionExpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwFunctionExpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwFunctionExpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwFunctionExpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferAppType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferAppType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "incorrect number of universe levels "};
static const lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27;
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_LevelSubst_apply(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_LevelSubst_applyList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_inferProjType___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "invalid projection"};
static const lean_object* l_Lean_Meta_inferProjType___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_inferProjType___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_inferProjType___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_inferProjType___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_inferProjType___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nfrom type"};
static const lean_object* l_Lean_Meta_inferProjType___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_inferProjType___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_inferProjType___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_inferProjType___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_inferProjType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferProjType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_inferProjType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_inferProjType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_inferProjType___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_inferProjType___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_inferProjType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferProjType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_throwTypeExpected___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "type expected"};
static const lean_object* l_Lean_Meta_throwTypeExpected___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_throwTypeExpected___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_throwTypeExpected___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_throwTypeExpected___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_throwTypeExpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwTypeExpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwTypeExpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwTypeExpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___closed__0 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___closed__0 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_throwUnknownMVar___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unknown metavariable '\?"};
static const lean_object* l_Lean_Meta_throwUnknownMVar___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_throwUnknownMVar___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_throwUnknownMVar___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_throwUnknownMVar___redArg___closed__1;
static const lean_string_object l_Lean_Meta_throwUnknownMVar___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Meta_throwUnknownMVar___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_throwUnknownMVar___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_throwUnknownMVar___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_throwUnknownMVar___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_throwUnknownMVar___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwUnknownMVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwUnknownMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwUnknownMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__0;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1;
static const lean_closure_object l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__2 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__3 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__5;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__6;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__8;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__9;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10;
static const lean_closure_object l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__11 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__11_value;
static const lean_closure_object l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instHashableExprConfigCacheKey___private__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__12 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__12_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "unexpected bound variable "};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__0 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferTypeImp___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferTypeImp___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferTypeImp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_InferType_0__Lean_Meta_isAlwaysZero(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isAlwaysZero___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp_spec__0(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isPropQuick(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isPropQuick___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isProp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_toleratesMistypedInstanceType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_toleratesMistypedInstanceType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_false_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_false_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_true_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_true_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_undef_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_undef_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_bvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_bvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_toArrowPropResult(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_toArrowPropResult___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_toLBool(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_toLBool___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_checkProp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "outParam"};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_checkProp___closed__0 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_checkProp___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_checkProp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_processResult(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isProofQuick(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isProofQuickApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isProofQuickApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isProofQuick___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isTypeQuickApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isTypeQuickApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeQuick(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeQuick___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevelQuick(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevelQuick___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevel___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevel___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeFormerType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isPropFormerType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeFormer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeFormer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "unexpected dependent type "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_arrowDomainsN_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_arrowDomainsN_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_arrowDomainsN___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "type "};
static const lean_object* l_Lean_Meta_arrowDomainsN___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_arrowDomainsN___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_arrowDomainsN___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_arrowDomainsN___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_arrowDomainsN___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " does not have "};
static const lean_object* l_Lean_Meta_arrowDomainsN___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_arrowDomainsN___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_arrowDomainsN___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_arrowDomainsN___lam__0___closed__3;
static const lean_string_object l_Lean_Meta_arrowDomainsN___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " parameters"};
static const lean_object* l_Lean_Meta_arrowDomainsN___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_arrowDomainsN___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_Meta_arrowDomainsN___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_arrowDomainsN___lam__0___closed__5;
LEAN_EXPORT lean_object* l_Lean_Meta_arrowDomainsN___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_arrowDomainsN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_arrowDomainsN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_arrowDomainsN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferArgumentTypesN(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_inferArgumentTypesN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_withImplicitConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__0_value;
static const lean_closure_object l_Lean_Meta_withImplicitConfig___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__1_value;
static const lean_closure_object l_Lean_Meta_withImplicitConfig___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__2_value;
static const lean_closure_object l_Lean_Meta_withImplicitConfig___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_withImplicitConfig___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__4;
static lean_once_cell_t l_Lean_Meta_withImplicitConfig___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__5;
static const lean_closure_object l_Lean_Meta_withImplicitConfig___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__6_value;
static const lean_closure_object l_Lean_Meta_withImplicitConfig___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__7_value;
static lean_once_cell_t l_Lean_Meta_withImplicitConfig___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__8;
static lean_once_cell_t l_Lean_Meta_withImplicitConfig___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__9;
static const lean_string_object l_Lean_Meta_withImplicitConfig___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__10_value;
static const lean_string_object l_Lean_Meta_withImplicitConfig___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "isDefEq"};
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__11_value;
static const lean_string_object l_Lean_Meta_withImplicitConfig___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "transparency"};
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__12_value;
static const lean_ctor_object l_Lean_Meta_withImplicitConfig___redArg___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_withImplicitConfig___redArg___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(210, 173, 228, 229, 125, 117, 225, 10)}};
static const lean_ctor_object l_Lean_Meta_withImplicitConfig___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__13_value_aux_1),((lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(172, 176, 248, 174, 183, 114, 204, 34)}};
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__13_value;
static const lean_string_object l_Lean_Meta_withImplicitConfig___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Meta_withImplicitConfig___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__14_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__15_value;
static lean_once_cell_t l_Lean_Meta_withImplicitConfig___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__16;
static const lean_string_object l_Lean_Meta_withImplicitConfig___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "raising transparency "};
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__17 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__17_value;
static lean_once_cell_t l_Lean_Meta_withImplicitConfig___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__18;
static const lean_string_object l_Lean_Meta_withImplicitConfig___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 11, .m_data = " → implicit"};
static const lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__19 = (const lean_object*)&l_Lean_Meta_withImplicitConfig___redArg___closed__19_value;
static lean_once_cell_t l_Lean_Meta_withImplicitConfig___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_withImplicitConfig___redArg___closed__20;
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExactInstancesConfig___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExactInstancesConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExactInstancesConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExactInstancesConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_respectTransparencyAtTypes___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_respectTransparencyAtTypes___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_respectTransparencyAtTypes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_respectTransparencyAtTypes___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitBVar(lean_object* v_start_1_, lean_object* v_stop_2_, lean_object* v_args_3_, lean_object* v_vidx_4_, lean_object* v_offset_5_){
_start:
{
lean_object* v_n_6_; lean_object* v___x_7_; uint8_t v___x_8_; 
v_n_6_ = lean_nat_sub(v_stop_2_, v_start_1_);
v___x_7_ = lean_nat_add(v_offset_5_, v_n_6_);
v___x_8_ = lean_nat_dec_lt(v_vidx_4_, v___x_7_);
lean_dec(v___x_7_);
if (v___x_8_ == 0)
{
lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_9_ = lean_nat_sub(v_vidx_4_, v_n_6_);
lean_dec(v_n_6_);
v___x_10_ = l_Lean_Expr_bvar___override(v___x_9_);
return v___x_10_;
}
else
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
lean_dec(v_n_6_);
v___x_11_ = l_Lean_instInhabitedExpr;
v___x_12_ = lean_nat_sub(v_vidx_4_, v_offset_5_);
v___x_13_ = lean_nat_sub(v_stop_2_, v___x_12_);
lean_dec(v___x_12_);
v___x_14_ = lean_unsigned_to_nat(1u);
v___x_15_ = lean_nat_sub(v___x_13_, v___x_14_);
lean_dec(v___x_13_);
v___x_16_ = lean_array_get_borrowed(v___x_11_, v_args_3_, v___x_15_);
lean_dec(v___x_15_);
v___x_17_ = lean_unsigned_to_nat(0u);
v___x_18_ = lean_expr_lift_loose_bvars(v___x_16_, v___x_17_, v_offset_5_);
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitBVar___boxed(lean_object* v_start_19_, lean_object* v_stop_20_, lean_object* v_args_21_, lean_object* v_vidx_22_, lean_object* v_offset_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitBVar(v_start_19_, v_stop_20_, v_args_21_, v_vidx_22_, v_offset_23_);
lean_dec(v_offset_23_);
lean_dec(v_vidx_22_);
lean_dec_ref(v_args_21_);
lean_dec(v_stop_20_);
lean_dec(v_start_19_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8_spec__10___redArg(lean_object* v_x_25_, lean_object* v_x_26_){
_start:
{
if (lean_obj_tag(v_x_26_) == 0)
{
return v_x_25_;
}
else
{
lean_object* v_key_27_; lean_object* v_value_28_; lean_object* v_tail_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_56_; 
v_key_27_ = lean_ctor_get(v_x_26_, 0);
v_value_28_ = lean_ctor_get(v_x_26_, 1);
v_tail_29_ = lean_ctor_get(v_x_26_, 2);
v_isSharedCheck_56_ = !lean_is_exclusive(v_x_26_);
if (v_isSharedCheck_56_ == 0)
{
v___x_31_ = v_x_26_;
v_isShared_32_ = v_isSharedCheck_56_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_tail_29_);
lean_inc(v_value_28_);
lean_inc(v_key_27_);
lean_dec(v_x_26_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_56_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v_fst_33_; lean_object* v_snd_34_; lean_object* v___x_35_; uint64_t v___x_36_; uint64_t v___x_37_; uint64_t v___x_38_; uint64_t v___x_39_; uint64_t v___x_40_; uint64_t v_fold_41_; uint64_t v___x_42_; uint64_t v___x_43_; uint64_t v___x_44_; size_t v___x_45_; size_t v___x_46_; size_t v___x_47_; size_t v___x_48_; size_t v___x_49_; lean_object* v___x_50_; lean_object* v___x_52_; 
v_fst_33_ = lean_ctor_get(v_key_27_, 0);
v_snd_34_ = lean_ctor_get(v_key_27_, 1);
v___x_35_ = lean_array_get_size(v_x_25_);
v___x_36_ = l_Lean_ExprStructEq_hash(v_fst_33_);
v___x_37_ = lean_uint64_of_nat(v_snd_34_);
v___x_38_ = lean_uint64_mix_hash(v___x_36_, v___x_37_);
v___x_39_ = 32ULL;
v___x_40_ = lean_uint64_shift_right(v___x_38_, v___x_39_);
v_fold_41_ = lean_uint64_xor(v___x_38_, v___x_40_);
v___x_42_ = 16ULL;
v___x_43_ = lean_uint64_shift_right(v_fold_41_, v___x_42_);
v___x_44_ = lean_uint64_xor(v_fold_41_, v___x_43_);
v___x_45_ = lean_uint64_to_usize(v___x_44_);
v___x_46_ = lean_usize_of_nat(v___x_35_);
v___x_47_ = ((size_t)1ULL);
v___x_48_ = lean_usize_sub(v___x_46_, v___x_47_);
v___x_49_ = lean_usize_land(v___x_45_, v___x_48_);
v___x_50_ = lean_array_uget_borrowed(v_x_25_, v___x_49_);
lean_inc(v___x_50_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 2, v___x_50_);
v___x_52_ = v___x_31_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v_key_27_);
lean_ctor_set(v_reuseFailAlloc_55_, 1, v_value_28_);
lean_ctor_set(v_reuseFailAlloc_55_, 2, v___x_50_);
v___x_52_ = v_reuseFailAlloc_55_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
lean_object* v___x_53_; 
v___x_53_ = lean_array_uset(v_x_25_, v___x_49_, v___x_52_);
v_x_25_ = v___x_53_;
v_x_26_ = v_tail_29_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8___redArg(lean_object* v_i_57_, lean_object* v_source_58_, lean_object* v_target_59_){
_start:
{
lean_object* v___x_60_; uint8_t v___x_61_; 
v___x_60_ = lean_array_get_size(v_source_58_);
v___x_61_ = lean_nat_dec_lt(v_i_57_, v___x_60_);
if (v___x_61_ == 0)
{
lean_dec_ref(v_source_58_);
lean_dec(v_i_57_);
return v_target_59_;
}
else
{
lean_object* v_es_62_; lean_object* v___x_63_; lean_object* v_source_64_; lean_object* v_target_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v_es_62_ = lean_array_fget(v_source_58_, v_i_57_);
v___x_63_ = lean_box(0);
v_source_64_ = lean_array_fset(v_source_58_, v_i_57_, v___x_63_);
v_target_65_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8_spec__10___redArg(v_target_59_, v_es_62_);
v___x_66_ = lean_unsigned_to_nat(1u);
v___x_67_ = lean_nat_add(v_i_57_, v___x_66_);
lean_dec(v_i_57_);
v_i_57_ = v___x_67_;
v_source_58_ = v_source_64_;
v_target_59_ = v_target_65_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3___redArg(lean_object* v_data_69_){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v_nbuckets_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_70_ = lean_array_get_size(v_data_69_);
v___x_71_ = lean_unsigned_to_nat(2u);
v_nbuckets_72_ = lean_nat_mul(v___x_70_, v___x_71_);
v___x_73_ = lean_unsigned_to_nat(0u);
v___x_74_ = lean_box(0);
v___x_75_ = lean_mk_array(v_nbuckets_72_, v___x_74_);
v___x_76_ = lean_array_propagate_mark(v_data_69_, v___x_75_);
v___x_77_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8___redArg(v___x_73_, v_data_69_, v___x_76_);
return v___x_77_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___redArg(lean_object* v_a_78_, lean_object* v_x_79_){
_start:
{
if (lean_obj_tag(v_x_79_) == 0)
{
uint8_t v___x_80_; 
v___x_80_ = 0;
return v___x_80_;
}
else
{
lean_object* v_key_81_; lean_object* v_tail_82_; lean_object* v_fst_83_; lean_object* v_snd_84_; lean_object* v_fst_85_; lean_object* v_snd_86_; uint8_t v___x_87_; 
v_key_81_ = lean_ctor_get(v_x_79_, 0);
v_tail_82_ = lean_ctor_get(v_x_79_, 2);
v_fst_83_ = lean_ctor_get(v_key_81_, 0);
v_snd_84_ = lean_ctor_get(v_key_81_, 1);
v_fst_85_ = lean_ctor_get(v_a_78_, 0);
v_snd_86_ = lean_ctor_get(v_a_78_, 1);
v___x_87_ = l_Lean_ExprStructEq_beq(v_fst_83_, v_fst_85_);
if (v___x_87_ == 0)
{
v_x_79_ = v_tail_82_;
goto _start;
}
else
{
uint8_t v___x_89_; 
v___x_89_ = lean_nat_dec_eq(v_snd_84_, v_snd_86_);
if (v___x_89_ == 0)
{
v_x_79_ = v_tail_82_;
goto _start;
}
else
{
return v___x_89_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___redArg___boxed(lean_object* v_a_91_, lean_object* v_x_92_){
_start:
{
uint8_t v_res_93_; lean_object* v_r_94_; 
v_res_93_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___redArg(v_a_91_, v_x_92_);
lean_dec(v_x_92_);
lean_dec_ref(v_a_91_);
v_r_94_ = lean_box(v_res_93_);
return v_r_94_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__4___redArg(lean_object* v_a_95_, lean_object* v_b_96_, lean_object* v_x_97_){
_start:
{
if (lean_obj_tag(v_x_97_) == 0)
{
lean_dec(v_b_96_);
lean_dec_ref(v_a_95_);
return v_x_97_;
}
else
{
lean_object* v_key_98_; lean_object* v_value_99_; lean_object* v_tail_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_116_; 
v_key_98_ = lean_ctor_get(v_x_97_, 0);
v_value_99_ = lean_ctor_get(v_x_97_, 1);
v_tail_100_ = lean_ctor_get(v_x_97_, 2);
v_isSharedCheck_116_ = !lean_is_exclusive(v_x_97_);
if (v_isSharedCheck_116_ == 0)
{
v___x_102_ = v_x_97_;
v_isShared_103_ = v_isSharedCheck_116_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_tail_100_);
lean_inc(v_value_99_);
lean_inc(v_key_98_);
lean_dec(v_x_97_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_116_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v_fst_109_; lean_object* v_snd_110_; lean_object* v_fst_111_; lean_object* v_snd_112_; uint8_t v___x_113_; 
v_fst_109_ = lean_ctor_get(v_key_98_, 0);
v_snd_110_ = lean_ctor_get(v_key_98_, 1);
v_fst_111_ = lean_ctor_get(v_a_95_, 0);
v_snd_112_ = lean_ctor_get(v_a_95_, 1);
v___x_113_ = l_Lean_ExprStructEq_beq(v_fst_109_, v_fst_111_);
if (v___x_113_ == 0)
{
goto v___jp_104_;
}
else
{
uint8_t v___x_114_; 
v___x_114_ = lean_nat_dec_eq(v_snd_110_, v_snd_112_);
if (v___x_114_ == 0)
{
goto v___jp_104_;
}
else
{
lean_object* v___x_115_; 
lean_del_object(v___x_102_);
lean_dec(v_value_99_);
lean_dec(v_key_98_);
v___x_115_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_115_, 0, v_a_95_);
lean_ctor_set(v___x_115_, 1, v_b_96_);
lean_ctor_set(v___x_115_, 2, v_tail_100_);
return v___x_115_;
}
}
v___jp_104_:
{
lean_object* v___x_105_; lean_object* v___x_107_; 
v___x_105_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__4___redArg(v_a_95_, v_b_96_, v_tail_100_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 2, v___x_105_);
v___x_107_ = v___x_102_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_108_; 
v_reuseFailAlloc_108_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_108_, 0, v_key_98_);
lean_ctor_set(v_reuseFailAlloc_108_, 1, v_value_99_);
lean_ctor_set(v_reuseFailAlloc_108_, 2, v___x_105_);
v___x_107_ = v_reuseFailAlloc_108_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
return v___x_107_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1___redArg(lean_object* v_m_117_, lean_object* v_a_118_, lean_object* v_b_119_){
_start:
{
lean_object* v_size_120_; lean_object* v_buckets_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_168_; 
v_size_120_ = lean_ctor_get(v_m_117_, 0);
v_buckets_121_ = lean_ctor_get(v_m_117_, 1);
v_isSharedCheck_168_ = !lean_is_exclusive(v_m_117_);
if (v_isSharedCheck_168_ == 0)
{
v___x_123_ = v_m_117_;
v_isShared_124_ = v_isSharedCheck_168_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_buckets_121_);
lean_inc(v_size_120_);
lean_dec(v_m_117_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_168_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v_fst_125_; lean_object* v_snd_126_; lean_object* v___x_127_; uint64_t v___x_128_; uint64_t v___x_129_; uint64_t v___x_130_; uint64_t v___x_131_; uint64_t v___x_132_; uint64_t v_fold_133_; uint64_t v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; size_t v___x_137_; size_t v___x_138_; size_t v___x_139_; size_t v___x_140_; size_t v___x_141_; lean_object* v_bkt_142_; uint8_t v___x_143_; 
v_fst_125_ = lean_ctor_get(v_a_118_, 0);
v_snd_126_ = lean_ctor_get(v_a_118_, 1);
v___x_127_ = lean_array_get_size(v_buckets_121_);
v___x_128_ = l_Lean_ExprStructEq_hash(v_fst_125_);
v___x_129_ = lean_uint64_of_nat(v_snd_126_);
v___x_130_ = lean_uint64_mix_hash(v___x_128_, v___x_129_);
v___x_131_ = 32ULL;
v___x_132_ = lean_uint64_shift_right(v___x_130_, v___x_131_);
v_fold_133_ = lean_uint64_xor(v___x_130_, v___x_132_);
v___x_134_ = 16ULL;
v___x_135_ = lean_uint64_shift_right(v_fold_133_, v___x_134_);
v___x_136_ = lean_uint64_xor(v_fold_133_, v___x_135_);
v___x_137_ = lean_uint64_to_usize(v___x_136_);
v___x_138_ = lean_usize_of_nat(v___x_127_);
v___x_139_ = ((size_t)1ULL);
v___x_140_ = lean_usize_sub(v___x_138_, v___x_139_);
v___x_141_ = lean_usize_land(v___x_137_, v___x_140_);
v_bkt_142_ = lean_array_uget_borrowed(v_buckets_121_, v___x_141_);
v___x_143_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___redArg(v_a_118_, v_bkt_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; lean_object* v_size_x27_145_; lean_object* v___x_146_; lean_object* v_buckets_x27_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_144_ = lean_unsigned_to_nat(1u);
v_size_x27_145_ = lean_nat_add(v_size_120_, v___x_144_);
lean_dec(v_size_120_);
lean_inc(v_bkt_142_);
v___x_146_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_146_, 0, v_a_118_);
lean_ctor_set(v___x_146_, 1, v_b_119_);
lean_ctor_set(v___x_146_, 2, v_bkt_142_);
v_buckets_x27_147_ = lean_array_uset(v_buckets_121_, v___x_141_, v___x_146_);
v___x_148_ = lean_unsigned_to_nat(4u);
v___x_149_ = lean_nat_mul(v_size_x27_145_, v___x_148_);
v___x_150_ = lean_unsigned_to_nat(3u);
v___x_151_ = lean_nat_div(v___x_149_, v___x_150_);
lean_dec(v___x_149_);
v___x_152_ = lean_array_get_size(v_buckets_x27_147_);
v___x_153_ = lean_nat_dec_le(v___x_151_, v___x_152_);
lean_dec(v___x_151_);
if (v___x_153_ == 0)
{
lean_object* v_val_154_; lean_object* v___x_156_; 
v_val_154_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3___redArg(v_buckets_x27_147_);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v_val_154_);
lean_ctor_set(v___x_123_, 0, v_size_x27_145_);
v___x_156_ = v___x_123_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v_size_x27_145_);
lean_ctor_set(v_reuseFailAlloc_157_, 1, v_val_154_);
v___x_156_ = v_reuseFailAlloc_157_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
return v___x_156_;
}
}
else
{
lean_object* v___x_159_; 
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v_buckets_x27_147_);
lean_ctor_set(v___x_123_, 0, v_size_x27_145_);
v___x_159_ = v___x_123_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_size_x27_145_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_buckets_x27_147_);
v___x_159_ = v_reuseFailAlloc_160_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
return v___x_159_;
}
}
}
else
{
lean_object* v___x_161_; lean_object* v_buckets_x27_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; 
lean_inc(v_bkt_142_);
v___x_161_ = lean_box(0);
v_buckets_x27_162_ = lean_array_uset(v_buckets_121_, v___x_141_, v___x_161_);
v___x_163_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__4___redArg(v_a_118_, v_b_119_, v_bkt_142_);
v___x_164_ = lean_array_uset(v_buckets_x27_162_, v___x_141_, v___x_163_);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v___x_164_);
v___x_166_ = v___x_123_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v_size_120_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v___x_164_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
return v___x_166_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp_spec__6(lean_object* v_msg_169_){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_170_ = l_Lean_instInhabitedExpr;
v___x_171_ = lean_panic_fn_borrowed(v___x_170_, v_msg_169_);
return v___x_171_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__1(void){
_start:
{
lean_object* v___x_173_; lean_object* v___f_174_; 
v___x_173_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_174_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_174_, 0, v___x_173_);
return v___f_174_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3(lean_object* v_msg_184_, lean_object* v___y_185_){
_start:
{
lean_object* v___x_186_; lean_object* v___f_187_; lean_object* v___f_188_; lean_object* v___x_189_; lean_object* v___f_190_; lean_object* v___f_191_; lean_object* v___f_192_; lean_object* v___f_193_; lean_object* v___f_194_; lean_object* v___f_195_; lean_object* v___f_196_; lean_object* v___f_197_; lean_object* v___f_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_4808__overap_205_; lean_object* v___x_206_; 
v___x_186_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__0));
v___f_187_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__1, &l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__1_once, _init_l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__1);
v___f_188_ = lean_alloc_closure((void*)(l_instBEqProd___redArg___lam__0___boxed), 4, 2);
lean_closure_set(v___f_188_, 0, v___x_186_);
lean_closure_set(v___f_188_, 1, v___f_187_);
v___x_189_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__2));
v___f_190_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__3));
v___f_191_ = lean_alloc_closure((void*)(l_instHashableProd___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_191_, 0, v___x_189_);
lean_closure_set(v___f_191_, 1, v___f_190_);
v___f_192_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__4));
v___f_193_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__5));
v___f_194_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__6));
v___f_195_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__7));
v___f_196_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__8));
v___f_197_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__9));
v___f_198_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3___closed__10));
v___x_199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_199_, 0, v___f_192_);
lean_ctor_set(v___x_199_, 1, v___f_193_);
v___x_200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___f_194_);
lean_ctor_set(v___x_200_, 2, v___f_195_);
lean_ctor_set(v___x_200_, 3, v___f_196_);
lean_ctor_set(v___x_200_, 4, v___f_197_);
v___x_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
lean_ctor_set(v___x_201_, 1, v___f_198_);
v___x_202_ = l_Lean_MonadStateCacheT_instMonad___redArg(v___f_188_, v___f_191_, v___x_201_);
v___x_203_ = l_Lean_instInhabitedExpr;
v___x_204_ = l_instInhabitedOfMonad___redArg(v___x_202_, v___x_203_);
v___x_4808__overap_205_ = lean_panic_fn_borrowed(v___x_204_, v_msg_184_);
lean_dec(v___x_204_);
v___x_206_ = lean_apply_1(v___x_4808__overap_205_, v___y_185_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___redArg(lean_object* v_a_207_, lean_object* v_x_208_){
_start:
{
if (lean_obj_tag(v_x_208_) == 0)
{
lean_object* v___x_209_; 
v___x_209_ = lean_box(0);
return v___x_209_;
}
else
{
lean_object* v_key_210_; lean_object* v_value_211_; lean_object* v_tail_212_; lean_object* v_fst_213_; lean_object* v_snd_214_; lean_object* v_fst_215_; lean_object* v_snd_216_; uint8_t v___x_217_; 
v_key_210_ = lean_ctor_get(v_x_208_, 0);
v_value_211_ = lean_ctor_get(v_x_208_, 1);
v_tail_212_ = lean_ctor_get(v_x_208_, 2);
v_fst_213_ = lean_ctor_get(v_key_210_, 0);
v_snd_214_ = lean_ctor_get(v_key_210_, 1);
v_fst_215_ = lean_ctor_get(v_a_207_, 0);
v_snd_216_ = lean_ctor_get(v_a_207_, 1);
v___x_217_ = l_Lean_ExprStructEq_beq(v_fst_213_, v_fst_215_);
if (v___x_217_ == 0)
{
v_x_208_ = v_tail_212_;
goto _start;
}
else
{
uint8_t v___x_219_; 
v___x_219_ = lean_nat_dec_eq(v_snd_214_, v_snd_216_);
if (v___x_219_ == 0)
{
v_x_208_ = v_tail_212_;
goto _start;
}
else
{
lean_object* v___x_221_; 
lean_inc(v_value_211_);
v___x_221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_221_, 0, v_value_211_);
return v___x_221_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___redArg___boxed(lean_object* v_a_222_, lean_object* v_x_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___redArg(v_a_222_, v_x_223_);
lean_dec(v_x_223_);
lean_dec_ref(v_a_222_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___redArg(lean_object* v_m_225_, lean_object* v_a_226_){
_start:
{
lean_object* v_buckets_227_; lean_object* v_fst_228_; lean_object* v_snd_229_; lean_object* v___x_230_; uint64_t v___x_231_; uint64_t v___x_232_; uint64_t v___x_233_; uint64_t v___x_234_; uint64_t v___x_235_; uint64_t v_fold_236_; uint64_t v___x_237_; uint64_t v___x_238_; uint64_t v___x_239_; size_t v___x_240_; size_t v___x_241_; size_t v___x_242_; size_t v___x_243_; size_t v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; 
v_buckets_227_ = lean_ctor_get(v_m_225_, 1);
v_fst_228_ = lean_ctor_get(v_a_226_, 0);
v_snd_229_ = lean_ctor_get(v_a_226_, 1);
v___x_230_ = lean_array_get_size(v_buckets_227_);
v___x_231_ = l_Lean_ExprStructEq_hash(v_fst_228_);
v___x_232_ = lean_uint64_of_nat(v_snd_229_);
v___x_233_ = lean_uint64_mix_hash(v___x_231_, v___x_232_);
v___x_234_ = 32ULL;
v___x_235_ = lean_uint64_shift_right(v___x_233_, v___x_234_);
v_fold_236_ = lean_uint64_xor(v___x_233_, v___x_235_);
v___x_237_ = 16ULL;
v___x_238_ = lean_uint64_shift_right(v_fold_236_, v___x_237_);
v___x_239_ = lean_uint64_xor(v_fold_236_, v___x_238_);
v___x_240_ = lean_uint64_to_usize(v___x_239_);
v___x_241_ = lean_usize_of_nat(v___x_230_);
v___x_242_ = ((size_t)1ULL);
v___x_243_ = lean_usize_sub(v___x_241_, v___x_242_);
v___x_244_ = lean_usize_land(v___x_240_, v___x_243_);
v___x_245_ = lean_array_uget_borrowed(v_buckets_227_, v___x_244_);
v___x_246_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___redArg(v_a_226_, v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___redArg___boxed(lean_object* v_m_247_, lean_object* v_a_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___redArg(v_m_247_, v_a_248_);
lean_dec_ref(v_a_248_);
lean_dec_ref(v_m_247_);
return v_res_249_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__3(void){
_start:
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_253_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__2));
v___x_254_ = lean_unsigned_to_nat(21u);
v___x_255_ = lean_unsigned_to_nat(96u);
v___x_256_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__1));
v___x_257_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0));
v___x_258_ = l_mkPanicMessageWithDecl(v___x_257_, v___x_256_, v___x_255_, v___x_254_, v___x_253_);
return v___x_258_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__4(void){
_start:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_259_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__2));
v___x_260_ = lean_unsigned_to_nat(21u);
v___x_261_ = lean_unsigned_to_nat(97u);
v___x_262_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__1));
v___x_263_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0));
v___x_264_ = l_mkPanicMessageWithDecl(v___x_263_, v___x_262_, v___x_261_, v___x_260_, v___x_259_);
return v___x_264_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__5(void){
_start:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_265_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__2));
v___x_266_ = lean_unsigned_to_nat(21u);
v___x_267_ = lean_unsigned_to_nat(98u);
v___x_268_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__1));
v___x_269_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0));
v___x_270_ = l_mkPanicMessageWithDecl(v___x_269_, v___x_268_, v___x_267_, v___x_266_, v___x_265_);
return v___x_270_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__6(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
v___x_271_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__2));
v___x_272_ = lean_unsigned_to_nat(21u);
v___x_273_ = lean_unsigned_to_nat(95u);
v___x_274_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__1));
v___x_275_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0));
v___x_276_ = l_mkPanicMessageWithDecl(v___x_275_, v___x_274_, v___x_273_, v___x_272_, v___x_271_);
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta(lean_object* v_start_277_, lean_object* v_stop_278_, lean_object* v_args_279_, lean_object* v_e_280_, lean_object* v_offset_281_, lean_object* v_a_282_){
_start:
{
lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_283_ = l_Lean_Expr_looseBVarRange(v_e_280_);
v___x_284_ = lean_nat_dec_le(v___x_283_, v_offset_281_);
lean_dec(v___x_283_);
if (v___x_284_ == 0)
{
if (lean_obj_tag(v_e_280_) == 5)
{
lean_object* v_fn_285_; lean_object* v_arg_286_; lean_object* v___x_287_; lean_object* v___x_288_; 
v_fn_285_ = lean_ctor_get(v_e_280_, 0);
lean_inc_ref(v_fn_285_);
v_arg_286_ = lean_ctor_get(v_e_280_, 1);
lean_inc_ref(v_arg_286_);
lean_inc(v_offset_281_);
lean_inc_ref(v_e_280_);
v___x_287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_287_, 0, v_e_280_);
lean_ctor_set(v___x_287_, 1, v_offset_281_);
v___x_288_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___redArg(v_a_282_, v___x_287_);
if (lean_obj_tag(v___x_288_) == 0)
{
lean_object* v___x_289_; lean_object* v_fst_290_; lean_object* v_snd_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_299_; 
v___x_289_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp(v_start_277_, v_stop_278_, v_args_279_, v_e_280_, v_fn_285_, v_arg_286_, v_offset_281_, v_a_282_);
v_fst_290_ = lean_ctor_get(v___x_289_, 0);
v_snd_291_ = lean_ctor_get(v___x_289_, 1);
v_isSharedCheck_299_ = !lean_is_exclusive(v___x_289_);
if (v_isSharedCheck_299_ == 0)
{
v___x_293_ = v___x_289_;
v_isShared_294_ = v_isSharedCheck_299_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_snd_291_);
lean_inc(v_fst_290_);
lean_dec(v___x_289_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_299_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___x_295_; lean_object* v___x_297_; 
lean_inc(v_fst_290_);
v___x_295_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1___redArg(v_snd_291_, v___x_287_, v_fst_290_);
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 1, v___x_295_);
v___x_297_ = v___x_293_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_fst_290_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v___x_295_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
}
else
{
lean_object* v_val_300_; lean_object* v___x_301_; 
lean_dec_ref_known(v___x_287_, 2);
lean_dec_ref(v_arg_286_);
lean_dec_ref_known(v_e_280_, 2);
lean_dec_ref(v_fn_285_);
lean_dec(v_offset_281_);
v_val_300_ = lean_ctor_get(v___x_288_, 0);
lean_inc(v_val_300_);
lean_dec_ref_known(v___x_288_, 1);
v___x_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_301_, 0, v_val_300_);
lean_ctor_set(v___x_301_, 1, v_a_282_);
return v___x_301_;
}
}
else
{
lean_object* v___x_302_; 
v___x_302_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_277_, v_stop_278_, v_args_279_, v_e_280_, v_offset_281_, v_a_282_);
return v___x_302_;
}
}
else
{
lean_object* v___x_303_; 
lean_dec(v_offset_281_);
v___x_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_303_, 0, v_e_280_);
lean_ctor_set(v___x_303_, 1, v_a_282_);
return v___x_303_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__3(void){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_307_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__2));
v___x_308_ = lean_unsigned_to_nat(18u);
v___x_309_ = lean_unsigned_to_nat(1938u);
v___x_310_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__1));
v___x_311_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__0));
v___x_312_ = l_mkPanicMessageWithDecl(v___x_311_, v___x_310_, v___x_309_, v___x_308_, v___x_307_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp(lean_object* v_start_313_, lean_object* v_stop_314_, lean_object* v_args_315_, lean_object* v_e_316_, lean_object* v_f_317_, lean_object* v_a_318_, lean_object* v_offset_319_, lean_object* v_a_320_){
_start:
{
lean_object* v___x_321_; lean_object* v_fst_322_; lean_object* v_snd_323_; lean_object* v___x_324_; 
lean_inc(v_offset_319_);
v___x_321_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta(v_start_313_, v_stop_314_, v_args_315_, v_f_317_, v_offset_319_, v_a_320_);
v_fst_322_ = lean_ctor_get(v___x_321_, 0);
lean_inc(v_fst_322_);
v_snd_323_ = lean_ctor_get(v___x_321_, 1);
lean_inc(v_snd_323_);
lean_dec_ref(v___x_321_);
v___x_324_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_313_, v_stop_314_, v_args_315_, v_a_318_, v_offset_319_, v_snd_323_);
if (lean_obj_tag(v_e_316_) == 5)
{
lean_object* v_fst_325_; lean_object* v_snd_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_349_; 
v_fst_325_ = lean_ctor_get(v___x_324_, 0);
v_snd_326_ = lean_ctor_get(v___x_324_, 1);
v_isSharedCheck_349_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_349_ == 0)
{
v___x_328_ = v___x_324_;
v_isShared_329_ = v_isSharedCheck_349_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_snd_326_);
lean_inc(v_fst_325_);
lean_dec(v___x_324_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_349_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v_fn_330_; lean_object* v_arg_331_; size_t v___x_332_; size_t v___x_333_; uint8_t v___x_334_; 
v_fn_330_ = lean_ctor_get(v_e_316_, 0);
v_arg_331_ = lean_ctor_get(v_e_316_, 1);
v___x_332_ = lean_ptr_addr(v_fn_330_);
v___x_333_ = lean_ptr_addr(v_fst_322_);
v___x_334_ = lean_usize_dec_eq(v___x_332_, v___x_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_337_; 
lean_dec_ref_known(v_e_316_, 2);
v___x_335_ = l_Lean_Expr_app___override(v_fst_322_, v_fst_325_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 0, v___x_335_);
v___x_337_ = v___x_328_;
goto v_reusejp_336_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_snd_326_);
v___x_337_ = v_reuseFailAlloc_338_;
goto v_reusejp_336_;
}
v_reusejp_336_:
{
return v___x_337_;
}
}
else
{
size_t v___x_339_; size_t v___x_340_; uint8_t v___x_341_; 
v___x_339_ = lean_ptr_addr(v_arg_331_);
v___x_340_ = lean_ptr_addr(v_fst_325_);
v___x_341_ = lean_usize_dec_eq(v___x_339_, v___x_340_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; lean_object* v___x_344_; 
lean_dec_ref_known(v_e_316_, 2);
v___x_342_ = l_Lean_Expr_app___override(v_fst_322_, v_fst_325_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 0, v___x_342_);
v___x_344_ = v___x_328_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v___x_342_);
lean_ctor_set(v_reuseFailAlloc_345_, 1, v_snd_326_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
else
{
lean_object* v___x_347_; 
lean_dec(v_fst_325_);
lean_dec(v_fst_322_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 0, v_e_316_);
v___x_347_ = v___x_328_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_e_316_);
lean_ctor_set(v_reuseFailAlloc_348_, 1, v_snd_326_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
}
}
}
else
{
lean_object* v_snd_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_359_; 
lean_dec(v_fst_322_);
lean_dec_ref(v_e_316_);
v_snd_350_ = lean_ctor_get(v___x_324_, 1);
v_isSharedCheck_359_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_359_ == 0)
{
lean_object* v_unused_360_; 
v_unused_360_ = lean_ctor_get(v___x_324_, 0);
lean_dec(v_unused_360_);
v___x_352_ = v___x_324_;
v_isShared_353_ = v_isSharedCheck_359_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_snd_350_);
lean_dec(v___x_324_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_359_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_357_; 
v___x_354_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__3, &l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__3_once, _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___closed__3);
v___x_355_ = l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp_spec__6(v___x_354_);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 0, v___x_355_);
v___x_357_ = v___x_352_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_355_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v_snd_350_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__7(void){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_361_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__2));
v___x_362_ = lean_unsigned_to_nat(21u);
v___x_363_ = lean_unsigned_to_nat(99u);
v___x_364_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__1));
v___x_365_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0));
v___x_366_ = l_mkPanicMessageWithDecl(v___x_365_, v___x_364_, v___x_363_, v___x_362_, v___x_361_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(lean_object* v_start_367_, lean_object* v_stop_368_, lean_object* v_args_369_, lean_object* v_e_370_, lean_object* v_offset_371_, lean_object* v_a_372_){
_start:
{
lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_373_ = l_Lean_Expr_looseBVarRange(v_e_370_);
v___x_374_ = lean_nat_dec_le(v___x_373_, v_offset_371_);
lean_dec(v___x_373_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; lean_object* v_fst_377_; lean_object* v_snd_378_; lean_object* v___y_382_; lean_object* v___x_385_; 
lean_inc(v_offset_371_);
lean_inc_ref(v_e_370_);
v___x_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_375_, 0, v_e_370_);
lean_ctor_set(v___x_375_, 1, v_offset_371_);
v___x_385_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___redArg(v_a_372_, v___x_375_);
if (lean_obj_tag(v___x_385_) == 0)
{
switch(lean_obj_tag(v_e_370_))
{
case 0:
{
lean_object* v_deBruijnIndex_386_; lean_object* v___x_387_; 
v_deBruijnIndex_386_ = lean_ctor_get(v_e_370_, 0);
lean_inc(v_deBruijnIndex_386_);
lean_dec_ref_known(v_e_370_, 1);
v___x_387_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitBVar(v_start_367_, v_stop_368_, v_args_369_, v_deBruijnIndex_386_, v_offset_371_);
lean_dec(v_offset_371_);
lean_dec(v_deBruijnIndex_386_);
v_fst_377_ = v___x_387_;
v_snd_378_ = v_a_372_;
goto v___jp_376_;
}
case 1:
{
lean_object* v___x_388_; lean_object* v___x_389_; 
lean_dec_ref_known(v_e_370_, 1);
lean_dec(v_offset_371_);
v___x_388_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__3, &l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__3_once, _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__3);
v___x_389_ = l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3(v___x_388_, v_a_372_);
v___y_382_ = v___x_389_;
goto v___jp_381_;
}
case 2:
{
lean_object* v___x_390_; lean_object* v___x_391_; 
lean_dec_ref_known(v_e_370_, 1);
lean_dec(v_offset_371_);
v___x_390_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__4, &l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__4_once, _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__4);
v___x_391_ = l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3(v___x_390_, v_a_372_);
v___y_382_ = v___x_391_;
goto v___jp_381_;
}
case 3:
{
lean_object* v___x_392_; lean_object* v___x_393_; 
lean_dec_ref_known(v_e_370_, 1);
lean_dec(v_offset_371_);
v___x_392_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__5, &l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__5_once, _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__5);
v___x_393_ = l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3(v___x_392_, v_a_372_);
v___y_382_ = v___x_393_;
goto v___jp_381_;
}
case 4:
{
lean_object* v___x_394_; lean_object* v___x_395_; 
lean_dec_ref_known(v_e_370_, 2);
lean_dec(v_offset_371_);
v___x_394_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__6, &l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__6_once, _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__6);
v___x_395_ = l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3(v___x_394_, v_a_372_);
v___y_382_ = v___x_395_;
goto v___jp_381_;
}
case 5:
{
lean_object* v_fn_396_; lean_object* v_arg_397_; lean_object* v_head_398_; uint8_t v___x_399_; 
v_fn_396_ = lean_ctor_get(v_e_370_, 0);
v_arg_397_ = lean_ctor_get(v_e_370_, 1);
v_head_398_ = l_Lean_Expr_getAppFn(v_e_370_);
v___x_399_ = l_Lean_Expr_isBVar(v_head_398_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; 
lean_inc_ref(v_arg_397_);
lean_inc_ref(v_fn_396_);
lean_dec_ref(v_head_398_);
v___x_400_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp(v_start_367_, v_stop_368_, v_args_369_, v_e_370_, v_fn_396_, v_arg_397_, v_offset_371_, v_a_372_);
v___y_382_ = v___x_400_;
goto v___jp_381_;
}
else
{
lean_object* v___x_401_; lean_object* v_fst_402_; lean_object* v_snd_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; size_t v_sz_407_; size_t v___x_408_; lean_object* v___x_409_; lean_object* v_fst_410_; lean_object* v_snd_411_; lean_object* v___x_412_; 
lean_inc(v_offset_371_);
v___x_401_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_head_398_, v_offset_371_, v_a_372_);
v_fst_402_ = lean_ctor_get(v___x_401_, 0);
lean_inc(v_fst_402_);
v_snd_403_ = lean_ctor_get(v___x_401_, 1);
lean_inc(v_snd_403_);
lean_dec_ref(v___x_401_);
v___x_404_ = l_Lean_Expr_getAppNumArgs(v_e_370_);
v___x_405_ = lean_mk_empty_array_with_capacity(v___x_404_);
lean_dec(v___x_404_);
v___x_406_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_370_, v___x_405_);
v_sz_407_ = lean_array_size(v___x_406_);
v___x_408_ = ((size_t)0ULL);
v___x_409_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__4(v_start_367_, v_stop_368_, v_args_369_, v_offset_371_, v_sz_407_, v___x_408_, v___x_406_, v_snd_403_);
v_fst_410_ = lean_ctor_get(v___x_409_, 0);
lean_inc(v_fst_410_);
v_snd_411_ = lean_ctor_get(v___x_409_, 1);
lean_inc(v_snd_411_);
lean_dec_ref(v___x_409_);
v___x_412_ = l_Lean_Expr_betaRev(v_fst_402_, v_fst_410_, v___x_374_, v___x_374_);
lean_dec(v_fst_410_);
v_fst_377_ = v___x_412_;
v_snd_378_ = v_snd_411_;
goto v___jp_376_;
}
}
case 6:
{
lean_object* v_binderName_413_; lean_object* v_binderType_414_; lean_object* v_body_415_; uint8_t v_binderInfo_416_; lean_object* v___x_417_; lean_object* v_fst_418_; lean_object* v_snd_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v_fst_423_; lean_object* v_snd_424_; size_t v___x_425_; size_t v___x_426_; uint8_t v___x_427_; 
v_binderName_413_ = lean_ctor_get(v_e_370_, 0);
v_binderType_414_ = lean_ctor_get(v_e_370_, 1);
v_body_415_ = lean_ctor_get(v_e_370_, 2);
v_binderInfo_416_ = lean_ctor_get_uint8(v_e_370_, sizeof(void*)*3 + 8);
lean_inc(v_offset_371_);
lean_inc_ref(v_binderType_414_);
v___x_417_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_binderType_414_, v_offset_371_, v_a_372_);
v_fst_418_ = lean_ctor_get(v___x_417_, 0);
lean_inc(v_fst_418_);
v_snd_419_ = lean_ctor_get(v___x_417_, 1);
lean_inc(v_snd_419_);
lean_dec_ref(v___x_417_);
v___x_420_ = lean_unsigned_to_nat(1u);
v___x_421_ = lean_nat_add(v_offset_371_, v___x_420_);
lean_dec(v_offset_371_);
lean_inc_ref(v_body_415_);
v___x_422_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_body_415_, v___x_421_, v_snd_419_);
v_fst_423_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_fst_423_);
v_snd_424_ = lean_ctor_get(v___x_422_, 1);
lean_inc(v_snd_424_);
lean_dec_ref(v___x_422_);
v___x_425_ = lean_ptr_addr(v_binderType_414_);
v___x_426_ = lean_ptr_addr(v_fst_418_);
v___x_427_ = lean_usize_dec_eq(v___x_425_, v___x_426_);
if (v___x_427_ == 0)
{
lean_object* v___x_428_; 
lean_inc(v_binderName_413_);
lean_dec_ref_known(v_e_370_, 3);
v___x_428_ = l_Lean_Expr_lam___override(v_binderName_413_, v_fst_418_, v_fst_423_, v_binderInfo_416_);
v_fst_377_ = v___x_428_;
v_snd_378_ = v_snd_424_;
goto v___jp_376_;
}
else
{
size_t v___x_429_; size_t v___x_430_; uint8_t v___x_431_; 
v___x_429_ = lean_ptr_addr(v_body_415_);
v___x_430_ = lean_ptr_addr(v_fst_423_);
v___x_431_ = lean_usize_dec_eq(v___x_429_, v___x_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_432_; 
lean_inc(v_binderName_413_);
lean_dec_ref_known(v_e_370_, 3);
v___x_432_ = l_Lean_Expr_lam___override(v_binderName_413_, v_fst_418_, v_fst_423_, v_binderInfo_416_);
v_fst_377_ = v___x_432_;
v_snd_378_ = v_snd_424_;
goto v___jp_376_;
}
else
{
uint8_t v___x_433_; 
v___x_433_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_416_, v_binderInfo_416_);
if (v___x_433_ == 0)
{
lean_object* v___x_434_; 
lean_inc(v_binderName_413_);
lean_dec_ref_known(v_e_370_, 3);
v___x_434_ = l_Lean_Expr_lam___override(v_binderName_413_, v_fst_418_, v_fst_423_, v_binderInfo_416_);
v_fst_377_ = v___x_434_;
v_snd_378_ = v_snd_424_;
goto v___jp_376_;
}
else
{
lean_dec(v_fst_423_);
lean_dec(v_fst_418_);
v_fst_377_ = v_e_370_;
v_snd_378_ = v_snd_424_;
goto v___jp_376_;
}
}
}
}
case 7:
{
lean_object* v_binderName_435_; lean_object* v_binderType_436_; lean_object* v_body_437_; uint8_t v_binderInfo_438_; lean_object* v___x_439_; lean_object* v_fst_440_; lean_object* v_snd_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v_fst_445_; lean_object* v_snd_446_; size_t v___x_447_; size_t v___x_448_; uint8_t v___x_449_; 
v_binderName_435_ = lean_ctor_get(v_e_370_, 0);
v_binderType_436_ = lean_ctor_get(v_e_370_, 1);
v_body_437_ = lean_ctor_get(v_e_370_, 2);
v_binderInfo_438_ = lean_ctor_get_uint8(v_e_370_, sizeof(void*)*3 + 8);
lean_inc(v_offset_371_);
lean_inc_ref(v_binderType_436_);
v___x_439_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_binderType_436_, v_offset_371_, v_a_372_);
v_fst_440_ = lean_ctor_get(v___x_439_, 0);
lean_inc(v_fst_440_);
v_snd_441_ = lean_ctor_get(v___x_439_, 1);
lean_inc(v_snd_441_);
lean_dec_ref(v___x_439_);
v___x_442_ = lean_unsigned_to_nat(1u);
v___x_443_ = lean_nat_add(v_offset_371_, v___x_442_);
lean_dec(v_offset_371_);
lean_inc_ref(v_body_437_);
v___x_444_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_body_437_, v___x_443_, v_snd_441_);
v_fst_445_ = lean_ctor_get(v___x_444_, 0);
lean_inc(v_fst_445_);
v_snd_446_ = lean_ctor_get(v___x_444_, 1);
lean_inc(v_snd_446_);
lean_dec_ref(v___x_444_);
v___x_447_ = lean_ptr_addr(v_binderType_436_);
v___x_448_ = lean_ptr_addr(v_fst_440_);
v___x_449_ = lean_usize_dec_eq(v___x_447_, v___x_448_);
if (v___x_449_ == 0)
{
lean_object* v___x_450_; 
lean_inc(v_binderName_435_);
lean_dec_ref_known(v_e_370_, 3);
v___x_450_ = l_Lean_Expr_forallE___override(v_binderName_435_, v_fst_440_, v_fst_445_, v_binderInfo_438_);
v_fst_377_ = v___x_450_;
v_snd_378_ = v_snd_446_;
goto v___jp_376_;
}
else
{
size_t v___x_451_; size_t v___x_452_; uint8_t v___x_453_; 
v___x_451_ = lean_ptr_addr(v_body_437_);
v___x_452_ = lean_ptr_addr(v_fst_445_);
v___x_453_ = lean_usize_dec_eq(v___x_451_, v___x_452_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; 
lean_inc(v_binderName_435_);
lean_dec_ref_known(v_e_370_, 3);
v___x_454_ = l_Lean_Expr_forallE___override(v_binderName_435_, v_fst_440_, v_fst_445_, v_binderInfo_438_);
v_fst_377_ = v___x_454_;
v_snd_378_ = v_snd_446_;
goto v___jp_376_;
}
else
{
uint8_t v___x_455_; 
v___x_455_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_438_, v_binderInfo_438_);
if (v___x_455_ == 0)
{
lean_object* v___x_456_; 
lean_inc(v_binderName_435_);
lean_dec_ref_known(v_e_370_, 3);
v___x_456_ = l_Lean_Expr_forallE___override(v_binderName_435_, v_fst_440_, v_fst_445_, v_binderInfo_438_);
v_fst_377_ = v___x_456_;
v_snd_378_ = v_snd_446_;
goto v___jp_376_;
}
else
{
lean_dec(v_fst_445_);
lean_dec(v_fst_440_);
v_fst_377_ = v_e_370_;
v_snd_378_ = v_snd_446_;
goto v___jp_376_;
}
}
}
}
case 8:
{
lean_object* v_declName_457_; lean_object* v_type_458_; lean_object* v_value_459_; lean_object* v_body_460_; uint8_t v_nondep_461_; lean_object* v___x_462_; lean_object* v_fst_463_; lean_object* v_snd_464_; lean_object* v___x_465_; lean_object* v_fst_466_; lean_object* v_snd_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v_fst_471_; lean_object* v_snd_472_; size_t v___x_473_; size_t v___x_474_; uint8_t v___x_475_; 
v_declName_457_ = lean_ctor_get(v_e_370_, 0);
v_type_458_ = lean_ctor_get(v_e_370_, 1);
v_value_459_ = lean_ctor_get(v_e_370_, 2);
v_body_460_ = lean_ctor_get(v_e_370_, 3);
v_nondep_461_ = lean_ctor_get_uint8(v_e_370_, sizeof(void*)*4 + 8);
lean_inc_n(v_offset_371_, 2);
lean_inc_ref(v_type_458_);
v___x_462_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_type_458_, v_offset_371_, v_a_372_);
v_fst_463_ = lean_ctor_get(v___x_462_, 0);
lean_inc(v_fst_463_);
v_snd_464_ = lean_ctor_get(v___x_462_, 1);
lean_inc(v_snd_464_);
lean_dec_ref(v___x_462_);
lean_inc_ref(v_value_459_);
v___x_465_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_value_459_, v_offset_371_, v_snd_464_);
v_fst_466_ = lean_ctor_get(v___x_465_, 0);
lean_inc(v_fst_466_);
v_snd_467_ = lean_ctor_get(v___x_465_, 1);
lean_inc(v_snd_467_);
lean_dec_ref(v___x_465_);
v___x_468_ = lean_unsigned_to_nat(1u);
v___x_469_ = lean_nat_add(v_offset_371_, v___x_468_);
lean_dec(v_offset_371_);
lean_inc_ref(v_body_460_);
v___x_470_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_body_460_, v___x_469_, v_snd_467_);
v_fst_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_fst_471_);
v_snd_472_ = lean_ctor_get(v___x_470_, 1);
lean_inc(v_snd_472_);
lean_dec_ref(v___x_470_);
v___x_473_ = lean_ptr_addr(v_type_458_);
v___x_474_ = lean_ptr_addr(v_fst_463_);
v___x_475_ = lean_usize_dec_eq(v___x_473_, v___x_474_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; 
lean_inc(v_declName_457_);
lean_dec_ref_known(v_e_370_, 4);
v___x_476_ = l_Lean_Expr_letE___override(v_declName_457_, v_fst_463_, v_fst_466_, v_fst_471_, v_nondep_461_);
v_fst_377_ = v___x_476_;
v_snd_378_ = v_snd_472_;
goto v___jp_376_;
}
else
{
size_t v___x_477_; size_t v___x_478_; uint8_t v___x_479_; 
v___x_477_ = lean_ptr_addr(v_value_459_);
v___x_478_ = lean_ptr_addr(v_fst_466_);
v___x_479_ = lean_usize_dec_eq(v___x_477_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
lean_inc(v_declName_457_);
lean_dec_ref_known(v_e_370_, 4);
v___x_480_ = l_Lean_Expr_letE___override(v_declName_457_, v_fst_463_, v_fst_466_, v_fst_471_, v_nondep_461_);
v_fst_377_ = v___x_480_;
v_snd_378_ = v_snd_472_;
goto v___jp_376_;
}
else
{
size_t v___x_481_; size_t v___x_482_; uint8_t v___x_483_; 
v___x_481_ = lean_ptr_addr(v_body_460_);
v___x_482_ = lean_ptr_addr(v_fst_471_);
v___x_483_ = lean_usize_dec_eq(v___x_481_, v___x_482_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; 
lean_inc(v_declName_457_);
lean_dec_ref_known(v_e_370_, 4);
v___x_484_ = l_Lean_Expr_letE___override(v_declName_457_, v_fst_463_, v_fst_466_, v_fst_471_, v_nondep_461_);
v_fst_377_ = v___x_484_;
v_snd_378_ = v_snd_472_;
goto v___jp_376_;
}
else
{
lean_dec(v_fst_471_);
lean_dec(v_fst_466_);
lean_dec(v_fst_463_);
v_fst_377_ = v_e_370_;
v_snd_378_ = v_snd_472_;
goto v___jp_376_;
}
}
}
}
case 9:
{
lean_object* v___x_485_; lean_object* v___x_486_; 
lean_dec_ref_known(v_e_370_, 1);
lean_dec(v_offset_371_);
v___x_485_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__7, &l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__7_once, _init_l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__7);
v___x_486_ = l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__3(v___x_485_, v_a_372_);
v___y_382_ = v___x_486_;
goto v___jp_381_;
}
case 10:
{
lean_object* v_data_487_; lean_object* v_expr_488_; lean_object* v___x_489_; lean_object* v_fst_490_; lean_object* v_snd_491_; size_t v___x_492_; size_t v___x_493_; uint8_t v___x_494_; 
v_data_487_ = lean_ctor_get(v_e_370_, 0);
v_expr_488_ = lean_ctor_get(v_e_370_, 1);
lean_inc_ref(v_expr_488_);
v___x_489_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_expr_488_, v_offset_371_, v_a_372_);
v_fst_490_ = lean_ctor_get(v___x_489_, 0);
lean_inc(v_fst_490_);
v_snd_491_ = lean_ctor_get(v___x_489_, 1);
lean_inc(v_snd_491_);
lean_dec_ref(v___x_489_);
v___x_492_ = lean_ptr_addr(v_expr_488_);
v___x_493_ = lean_ptr_addr(v_fst_490_);
v___x_494_ = lean_usize_dec_eq(v___x_492_, v___x_493_);
if (v___x_494_ == 0)
{
lean_object* v___x_495_; 
lean_inc(v_data_487_);
lean_dec_ref_known(v_e_370_, 2);
v___x_495_ = l_Lean_Expr_mdata___override(v_data_487_, v_fst_490_);
v_fst_377_ = v___x_495_;
v_snd_378_ = v_snd_491_;
goto v___jp_376_;
}
else
{
lean_dec(v_fst_490_);
v_fst_377_ = v_e_370_;
v_snd_378_ = v_snd_491_;
goto v___jp_376_;
}
}
default: 
{
lean_object* v_typeName_496_; lean_object* v_idx_497_; lean_object* v_struct_498_; lean_object* v___x_499_; lean_object* v_fst_500_; lean_object* v_snd_501_; size_t v___x_502_; size_t v___x_503_; uint8_t v___x_504_; 
v_typeName_496_ = lean_ctor_get(v_e_370_, 0);
v_idx_497_ = lean_ctor_get(v_e_370_, 1);
v_struct_498_ = lean_ctor_get(v_e_370_, 2);
lean_inc_ref(v_struct_498_);
v___x_499_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_367_, v_stop_368_, v_args_369_, v_struct_498_, v_offset_371_, v_a_372_);
v_fst_500_ = lean_ctor_get(v___x_499_, 0);
lean_inc(v_fst_500_);
v_snd_501_ = lean_ctor_get(v___x_499_, 1);
lean_inc(v_snd_501_);
lean_dec_ref(v___x_499_);
v___x_502_ = lean_ptr_addr(v_struct_498_);
v___x_503_ = lean_ptr_addr(v_fst_500_);
v___x_504_ = lean_usize_dec_eq(v___x_502_, v___x_503_);
if (v___x_504_ == 0)
{
lean_object* v___x_505_; 
lean_inc(v_idx_497_);
lean_inc(v_typeName_496_);
lean_dec_ref_known(v_e_370_, 3);
v___x_505_ = l_Lean_Expr_proj___override(v_typeName_496_, v_idx_497_, v_fst_500_);
v_fst_377_ = v___x_505_;
v_snd_378_ = v_snd_501_;
goto v___jp_376_;
}
else
{
lean_dec(v_fst_500_);
v_fst_377_ = v_e_370_;
v_snd_378_ = v_snd_501_;
goto v___jp_376_;
}
}
}
}
else
{
lean_object* v_val_506_; lean_object* v___x_507_; 
lean_dec_ref_known(v___x_375_, 2);
lean_dec(v_offset_371_);
lean_dec_ref(v_e_370_);
v_val_506_ = lean_ctor_get(v___x_385_, 0);
lean_inc(v_val_506_);
lean_dec_ref_known(v___x_385_, 1);
v___x_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_507_, 0, v_val_506_);
lean_ctor_set(v___x_507_, 1, v_a_372_);
return v___x_507_;
}
v___jp_376_:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
lean_inc_ref(v_fst_377_);
v___x_379_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1___redArg(v_snd_378_, v___x_375_, v_fst_377_);
v___x_380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_380_, 0, v_fst_377_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
return v___x_380_;
}
v___jp_381_:
{
lean_object* v_fst_383_; lean_object* v_snd_384_; 
v_fst_383_ = lean_ctor_get(v___y_382_, 0);
lean_inc(v_fst_383_);
v_snd_384_ = lean_ctor_get(v___y_382_, 1);
lean_inc(v_snd_384_);
lean_dec_ref(v___y_382_);
v_fst_377_ = v_fst_383_;
v_snd_378_ = v_snd_384_;
goto v___jp_376_;
}
}
else
{
lean_object* v___x_508_; 
lean_dec(v_offset_371_);
v___x_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_508_, 0, v_e_370_);
lean_ctor_set(v___x_508_, 1, v_a_372_);
return v___x_508_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__4(lean_object* v_start_509_, lean_object* v_stop_510_, lean_object* v_args_511_, lean_object* v_offset_512_, size_t v_sz_513_, size_t v_i_514_, lean_object* v_bs_515_, lean_object* v___y_516_){
_start:
{
uint8_t v___x_517_; 
v___x_517_ = lean_usize_dec_lt(v_i_514_, v_sz_513_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; 
lean_dec(v_offset_512_);
v___x_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_518_, 0, v_bs_515_);
lean_ctor_set(v___x_518_, 1, v___y_516_);
return v___x_518_;
}
else
{
lean_object* v_v_519_; lean_object* v___x_520_; lean_object* v_fst_521_; lean_object* v_snd_522_; lean_object* v___x_523_; lean_object* v_bs_x27_524_; size_t v___x_525_; size_t v___x_526_; lean_object* v___x_527_; 
v_v_519_ = lean_array_uget_borrowed(v_bs_515_, v_i_514_);
lean_inc(v_offset_512_);
lean_inc(v_v_519_);
v___x_520_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_509_, v_stop_510_, v_args_511_, v_v_519_, v_offset_512_, v___y_516_);
v_fst_521_ = lean_ctor_get(v___x_520_, 0);
lean_inc(v_fst_521_);
v_snd_522_ = lean_ctor_get(v___x_520_, 1);
lean_inc(v_snd_522_);
lean_dec_ref(v___x_520_);
v___x_523_ = lean_unsigned_to_nat(0u);
v_bs_x27_524_ = lean_array_uset(v_bs_515_, v_i_514_, v___x_523_);
v___x_525_ = ((size_t)1ULL);
v___x_526_ = lean_usize_add(v_i_514_, v___x_525_);
v___x_527_ = lean_array_uset(v_bs_x27_524_, v_i_514_, v_fst_521_);
v_i_514_ = v___x_526_;
v_bs_515_ = v___x_527_;
v___y_516_ = v_snd_522_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__4___boxed(lean_object* v_start_529_, lean_object* v_stop_530_, lean_object* v_args_531_, lean_object* v_offset_532_, lean_object* v_sz_533_, lean_object* v_i_534_, lean_object* v_bs_535_, lean_object* v___y_536_){
_start:
{
size_t v_sz_boxed_537_; size_t v_i_boxed_538_; lean_object* v_res_539_; 
v_sz_boxed_537_ = lean_unbox_usize(v_sz_533_);
lean_dec(v_sz_533_);
v_i_boxed_538_ = lean_unbox_usize(v_i_534_);
lean_dec(v_i_534_);
v_res_539_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit_spec__4(v_start_529_, v_stop_530_, v_args_531_, v_offset_532_, v_sz_boxed_537_, v_i_boxed_538_, v_bs_535_, v___y_536_);
lean_dec_ref(v_args_531_);
lean_dec(v_stop_530_);
lean_dec(v_start_529_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta___boxed(lean_object* v_start_540_, lean_object* v_stop_541_, lean_object* v_args_542_, lean_object* v_e_543_, lean_object* v_offset_544_, lean_object* v_a_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta(v_start_540_, v_stop_541_, v_args_542_, v_e_543_, v_offset_544_, v_a_545_);
lean_dec_ref(v_args_542_);
lean_dec(v_stop_541_);
lean_dec(v_start_540_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp___boxed(lean_object* v_start_547_, lean_object* v_stop_548_, lean_object* v_args_549_, lean_object* v_e_550_, lean_object* v_f_551_, lean_object* v_a_552_, lean_object* v_offset_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp(v_start_547_, v_stop_548_, v_args_549_, v_e_550_, v_f_551_, v_a_552_, v_offset_553_, v_a_554_);
lean_dec_ref(v_args_549_);
lean_dec(v_stop_548_);
lean_dec(v_start_547_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___boxed(lean_object* v_start_556_, lean_object* v_stop_557_, lean_object* v_args_558_, lean_object* v_e_559_, lean_object* v_offset_560_, lean_object* v_a_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_556_, v_stop_557_, v_args_558_, v_e_559_, v_offset_560_, v_a_561_);
lean_dec_ref(v_args_558_);
lean_dec(v_stop_557_);
lean_dec(v_start_556_);
return v_res_562_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0(lean_object* v_00_u03b2_563_, lean_object* v_m_564_, lean_object* v_a_565_){
_start:
{
lean_object* v___x_566_; 
v___x_566_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___redArg(v_m_564_, v_a_565_);
return v___x_566_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0___boxed(lean_object* v_00_u03b2_567_, lean_object* v_m_568_, lean_object* v_a_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0(v_00_u03b2_567_, v_m_568_, v_a_569_);
lean_dec_ref(v_a_569_);
lean_dec_ref(v_m_568_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1(lean_object* v_00_u03b2_571_, lean_object* v_m_572_, lean_object* v_a_573_, lean_object* v_b_574_){
_start:
{
lean_object* v___x_575_; 
v___x_575_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1___redArg(v_m_572_, v_a_573_, v_b_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0(lean_object* v_00_u03b2_576_, lean_object* v_a_577_, lean_object* v_x_578_){
_start:
{
lean_object* v___x_579_; 
v___x_579_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___redArg(v_a_577_, v_x_578_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0___boxed(lean_object* v_00_u03b2_580_, lean_object* v_a_581_, lean_object* v_x_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__0_spec__0(v_00_u03b2_580_, v_a_581_, v_x_582_);
lean_dec(v_x_582_);
lean_dec_ref(v_a_581_);
return v_res_583_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2(lean_object* v_00_u03b2_584_, lean_object* v_a_585_, lean_object* v_x_586_){
_start:
{
uint8_t v___x_587_; 
v___x_587_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___redArg(v_a_585_, v_x_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2___boxed(lean_object* v_00_u03b2_588_, lean_object* v_a_589_, lean_object* v_x_590_){
_start:
{
uint8_t v_res_591_; lean_object* v_r_592_; 
v_res_591_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__2(v_00_u03b2_588_, v_a_589_, v_x_590_);
lean_dec(v_x_590_);
lean_dec_ref(v_a_589_);
v_r_592_ = lean_box(v_res_591_);
return v_r_592_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3(lean_object* v_00_u03b2_593_, lean_object* v_data_594_){
_start:
{
lean_object* v___x_595_; 
v___x_595_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3___redArg(v_data_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__4(lean_object* v_00_u03b2_596_, lean_object* v_a_597_, lean_object* v_b_598_, lean_object* v_x_599_){
_start:
{
lean_object* v___x_600_; 
v___x_600_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__4___redArg(v_a_597_, v_b_598_, v_x_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8(lean_object* v_00_u03b2_601_, lean_object* v_i_602_, lean_object* v_source_603_, lean_object* v_target_604_){
_start:
{
lean_object* v___x_605_; 
v___x_605_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8___redArg(v_i_602_, v_source_603_, v_target_604_);
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8_spec__10(lean_object* v_00_u03b2_606_, lean_object* v_x_607_, lean_object* v_x_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitWithoutBeta_spec__1_spec__3_spec__8_spec__10___redArg(v_x_607_, v_x_608_);
return v___x_609_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Expr_instantiateBetaRevRange_spec__0(lean_object* v_as_610_, size_t v_i_611_, size_t v_stop_612_){
_start:
{
uint8_t v___x_613_; 
v___x_613_ = lean_usize_dec_eq(v_i_611_, v_stop_612_);
if (v___x_613_ == 0)
{
lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_614_ = lean_array_uget_borrowed(v_as_610_, v_i_611_);
v___x_615_ = l_Lean_Expr_consumeMData(v___x_614_);
v___x_616_ = l_Lean_Expr_isLambda(v___x_615_);
lean_dec_ref(v___x_615_);
if (v___x_616_ == 0)
{
size_t v___x_617_; size_t v___x_618_; 
v___x_617_ = ((size_t)1ULL);
v___x_618_ = lean_usize_add(v_i_611_, v___x_617_);
v_i_611_ = v___x_618_;
goto _start;
}
else
{
return v___x_616_;
}
}
else
{
uint8_t v___x_620_; 
v___x_620_ = 0;
return v___x_620_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Expr_instantiateBetaRevRange_spec__0___boxed(lean_object* v_as_621_, lean_object* v_i_622_, lean_object* v_stop_623_){
_start:
{
size_t v_i_boxed_624_; size_t v_stop_boxed_625_; uint8_t v_res_626_; lean_object* v_r_627_; 
v_i_boxed_624_ = lean_unbox_usize(v_i_622_);
lean_dec(v_i_622_);
v_stop_boxed_625_ = lean_unbox_usize(v_stop_623_);
lean_dec(v_stop_623_);
v_res_626_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Expr_instantiateBetaRevRange_spec__0(v_as_621_, v_i_boxed_624_, v_stop_boxed_625_);
lean_dec_ref(v_as_621_);
v_r_627_ = lean_box(v_res_626_);
return v_r_627_;
}
}
static lean_object* _init_l_Lean_Expr_instantiateBetaRevRange___closed__2(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_630_ = ((lean_object*)(l_Lean_Expr_instantiateBetaRevRange___closed__1));
v___x_631_ = lean_unsigned_to_nat(4u);
v___x_632_ = lean_unsigned_to_nat(39u);
v___x_633_ = ((lean_object*)(l_Lean_Expr_instantiateBetaRevRange___closed__0));
v___x_634_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit___closed__0));
v___x_635_ = l_mkPanicMessageWithDecl(v___x_634_, v___x_633_, v___x_632_, v___x_631_, v___x_630_);
return v___x_635_;
}
}
static lean_object* _init_l_Lean_Expr_instantiateBetaRevRange___closed__3(void){
_start:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_636_ = lean_box(0);
v___x_637_ = lean_unsigned_to_nat(16u);
v___x_638_ = lean_mk_array(v___x_637_, v___x_636_);
return v___x_638_;
}
}
static lean_object* _init_l_Lean_Expr_instantiateBetaRevRange___closed__4(void){
_start:
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_639_ = lean_obj_once(&l_Lean_Expr_instantiateBetaRevRange___closed__3, &l_Lean_Expr_instantiateBetaRevRange___closed__3_once, _init_l_Lean_Expr_instantiateBetaRevRange___closed__3);
v___x_640_ = lean_unsigned_to_nat(0u);
v___x_641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_640_);
lean_ctor_set(v___x_641_, 1, v___x_639_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateBetaRevRange(lean_object* v_e_642_, lean_object* v_start_643_, lean_object* v_stop_644_, lean_object* v_args_645_){
_start:
{
uint8_t v___x_646_; 
v___x_646_ = l_Lean_Expr_hasLooseBVars(v_e_642_);
if (v___x_646_ == 0)
{
return v_e_642_;
}
else
{
uint8_t v___x_647_; 
v___x_647_ = lean_nat_dec_lt(v_start_643_, v_stop_644_);
if (v___x_647_ == 0)
{
return v_e_642_;
}
else
{
lean_object* v___x_648_; uint8_t v___x_649_; 
v___x_648_ = lean_array_get_size(v_args_645_);
v___x_649_ = lean_nat_dec_le(v_stop_644_, v___x_648_);
if (v___x_649_ == 0)
{
lean_object* v___x_650_; lean_object* v___x_651_; 
lean_dec_ref(v_e_642_);
v___x_650_ = lean_obj_once(&l_Lean_Expr_instantiateBetaRevRange___closed__2, &l_Lean_Expr_instantiateBetaRevRange___closed__2_once, _init_l_Lean_Expr_instantiateBetaRevRange___closed__2);
v___x_651_ = l_panic___at___00__private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visitApp_spec__6(v___x_650_);
return v___x_651_;
}
else
{
if (v___x_647_ == 0)
{
lean_object* v___x_652_; 
v___x_652_ = lean_expr_instantiate_rev_range(v_e_642_, v_start_643_, v_stop_644_, v_args_645_);
lean_dec_ref(v_e_642_);
return v___x_652_;
}
else
{
size_t v___x_653_; size_t v___x_654_; uint8_t v___x_655_; 
v___x_653_ = lean_usize_of_nat(v_start_643_);
v___x_654_ = lean_usize_of_nat(v_stop_644_);
v___x_655_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Expr_instantiateBetaRevRange_spec__0(v_args_645_, v___x_653_, v___x_654_);
if (v___x_655_ == 0)
{
lean_object* v___x_656_; 
v___x_656_ = lean_expr_instantiate_rev_range(v_e_642_, v_start_643_, v_stop_644_, v_args_645_);
lean_dec_ref(v_e_642_);
return v___x_656_;
}
else
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v_fst_660_; 
v___x_657_ = lean_unsigned_to_nat(0u);
v___x_658_ = lean_obj_once(&l_Lean_Expr_instantiateBetaRevRange___closed__4, &l_Lean_Expr_instantiateBetaRevRange___closed__4_once, _init_l_Lean_Expr_instantiateBetaRevRange___closed__4);
v___x_659_ = l___private_Lean_Meta_InferType_0__Lean_Expr_instantiateBetaRevRange_visit(v_start_643_, v_stop_644_, v_args_645_, v_e_642_, v___x_657_, v___x_658_);
v_fst_660_ = lean_ctor_get(v___x_659_, 0);
lean_inc(v_fst_660_);
lean_dec_ref(v___x_659_);
return v_fst_660_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_instantiateBetaRevRange___boxed(lean_object* v_e_661_, lean_object* v_start_662_, lean_object* v_stop_663_, lean_object* v_args_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Lean_Expr_instantiateBetaRevRange(v_e_661_, v_start_662_, v_stop_663_, v_args_664_);
lean_dec_ref(v_args_664_);
lean_dec(v_stop_663_);
lean_dec(v_start_662_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0_spec__0(lean_object* v_msgData_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
lean_object* v___x_672_; lean_object* v_env_673_; uint8_t v___x_674_; lean_object* v_env_675_; lean_object* v___x_676_; lean_object* v_toCold_677_; lean_object* v_mctx_678_; lean_object* v_lctx_679_; lean_object* v_options_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
v___x_672_ = lean_st_ref_get(v___y_670_);
v_env_673_ = lean_ctor_get(v___x_672_, 0);
lean_inc_ref(v_env_673_);
lean_dec(v___x_672_);
v___x_674_ = 0;
v_env_675_ = l_Lean_Environment_setRecordingDeps(v_env_673_, v___x_674_);
v___x_676_ = lean_st_ref_get(v___y_668_);
v_toCold_677_ = lean_ctor_get(v___y_669_, 0);
v_mctx_678_ = lean_ctor_get(v___x_676_, 0);
lean_inc_ref(v_mctx_678_);
lean_dec(v___x_676_);
v_lctx_679_ = lean_ctor_get(v___y_667_, 2);
v_options_680_ = lean_ctor_get(v_toCold_677_, 2);
lean_inc_ref(v_options_680_);
lean_inc_ref(v_lctx_679_);
v___x_681_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_681_, 0, v_env_675_);
lean_ctor_set(v___x_681_, 1, v_mctx_678_);
lean_ctor_set(v___x_681_, 2, v_lctx_679_);
lean_ctor_set(v___x_681_, 3, v_options_680_);
v___x_682_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
lean_ctor_set(v___x_682_, 1, v_msgData_666_);
v___x_683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_683_, 0, v___x_682_);
return v___x_683_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0_spec__0___boxed(lean_object* v_msgData_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_){
_start:
{
lean_object* v_res_690_; 
v_res_690_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0_spec__0(v_msgData_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec_ref(v___y_685_);
return v_res_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(lean_object* v_msg_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
lean_object* v_ref_697_; lean_object* v___x_698_; lean_object* v_a_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_707_; 
v_ref_697_ = lean_ctor_get(v___y_694_, 2);
v___x_698_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0_spec__0(v_msg_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
v_a_699_ = lean_ctor_get(v___x_698_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v___x_698_);
if (v_isSharedCheck_707_ == 0)
{
v___x_701_ = v___x_698_;
v_isShared_702_ = v_isSharedCheck_707_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_a_699_);
lean_dec(v___x_698_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_707_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_703_; lean_object* v___x_705_; 
lean_inc(v_ref_697_);
v___x_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_703_, 0, v_ref_697_);
lean_ctor_set(v___x_703_, 1, v_a_699_);
if (v_isShared_702_ == 0)
{
lean_ctor_set_tag(v___x_701_, 1);
lean_ctor_set(v___x_701_, 0, v___x_703_);
v___x_705_ = v___x_701_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v___x_703_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg___boxed(lean_object* v_msg_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v_msg_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
return v_res_714_;
}
}
static lean_object* _init_l_Lean_Meta_throwFunctionExpected___redArg___closed__1(void){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_716_ = ((lean_object*)(l_Lean_Meta_throwFunctionExpected___redArg___closed__0));
v___x_717_ = l_Lean_stringToMessageData(v___x_716_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwFunctionExpected___redArg(lean_object* v_f_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; 
v___x_724_ = lean_obj_once(&l_Lean_Meta_throwFunctionExpected___redArg___closed__1, &l_Lean_Meta_throwFunctionExpected___redArg___closed__1_once, _init_l_Lean_Meta_throwFunctionExpected___redArg___closed__1);
v___x_725_ = l_Lean_indentExpr(v_f_718_);
v___x_726_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_724_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
v___x_727_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_726_, v_a_719_, v_a_720_, v_a_721_, v_a_722_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwFunctionExpected___redArg___boxed(lean_object* v_f_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Lean_Meta_throwFunctionExpected___redArg(v_f_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
lean_dec(v_a_730_);
lean_dec_ref(v_a_729_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwFunctionExpected(lean_object* v_00_u03b1_735_, lean_object* v_f_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_Lean_Meta_throwFunctionExpected___redArg(v_f_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwFunctionExpected___boxed(lean_object* v_00_u03b1_743_, lean_object* v_f_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_){
_start:
{
lean_object* v_res_750_; 
v_res_750_ = l_Lean_Meta_throwFunctionExpected(v_00_u03b1_743_, v_f_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_);
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
lean_dec(v_a_746_);
lean_dec_ref(v_a_745_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0(lean_object* v_00_u03b1_751_, lean_object* v_msg_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v_msg_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___boxed(lean_object* v_00_u03b1_759_, lean_object* v_msg_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0(v_00_u03b1_759_, v_msg_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_);
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___redArg(lean_object* v_upperBound_767_, lean_object* v_args_768_, lean_object* v_f_769_, lean_object* v_a_770_, lean_object* v_b_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_){
_start:
{
lean_object* v_a_778_; uint8_t v___x_782_; 
v___x_782_ = lean_nat_dec_lt(v_a_770_, v_upperBound_767_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; 
lean_dec(v_a_770_);
lean_dec_ref(v_f_769_);
v___x_783_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_783_, 0, v_b_771_);
return v___x_783_;
}
else
{
lean_object* v_fst_784_; 
v_fst_784_ = lean_ctor_get(v_b_771_, 0);
lean_inc(v_fst_784_);
if (lean_obj_tag(v_fst_784_) == 7)
{
lean_object* v_snd_785_; lean_object* v___x_787_; uint8_t v_isShared_788_; uint8_t v_isSharedCheck_793_; 
v_snd_785_ = lean_ctor_get(v_b_771_, 1);
v_isSharedCheck_793_ = !lean_is_exclusive(v_b_771_);
if (v_isSharedCheck_793_ == 0)
{
lean_object* v_unused_794_; 
v_unused_794_ = lean_ctor_get(v_b_771_, 0);
lean_dec(v_unused_794_);
v___x_787_ = v_b_771_;
v_isShared_788_ = v_isSharedCheck_793_;
goto v_resetjp_786_;
}
else
{
lean_inc(v_snd_785_);
lean_dec(v_b_771_);
v___x_787_ = lean_box(0);
v_isShared_788_ = v_isSharedCheck_793_;
goto v_resetjp_786_;
}
v_resetjp_786_:
{
lean_object* v_body_789_; lean_object* v___x_791_; 
v_body_789_ = lean_ctor_get(v_fst_784_, 2);
lean_inc_ref(v_body_789_);
lean_dec_ref_known(v_fst_784_, 3);
if (v_isShared_788_ == 0)
{
lean_ctor_set(v___x_787_, 0, v_body_789_);
v___x_791_ = v___x_787_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v_body_789_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v_snd_785_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
v_a_778_ = v___x_791_;
goto v___jp_777_;
}
}
}
else
{
lean_object* v_snd_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_830_; 
v_snd_795_ = lean_ctor_get(v_b_771_, 1);
v_isSharedCheck_830_ = !lean_is_exclusive(v_b_771_);
if (v_isSharedCheck_830_ == 0)
{
lean_object* v_unused_831_; 
v_unused_831_ = lean_ctor_get(v_b_771_, 0);
lean_dec(v_unused_831_);
v___x_797_ = v_b_771_;
v_isShared_798_ = v_isSharedCheck_830_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_snd_795_);
lean_dec(v_b_771_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_830_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; 
v___x_799_ = lean_unsigned_to_nat(0u);
lean_inc(v_fst_784_);
v___x_800_ = l_Lean_Expr_instantiateBetaRevRange(v_fst_784_, v_snd_795_, v_a_770_, v_args_768_);
v___x_801_ = lean_whnf(v___x_800_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
if (lean_obj_tag(v___x_801_) == 0)
{
lean_object* v_a_802_; 
v_a_802_ = lean_ctor_get(v___x_801_, 0);
lean_inc(v_a_802_);
lean_dec_ref_known(v___x_801_, 1);
if (lean_obj_tag(v_a_802_) == 7)
{
lean_object* v_body_803_; lean_object* v___x_805_; 
lean_dec(v_snd_795_);
lean_dec(v_fst_784_);
v_body_803_ = lean_ctor_get(v_a_802_, 2);
lean_inc_ref(v_body_803_);
lean_dec_ref_known(v_a_802_, 3);
lean_inc(v_a_770_);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 1, v_a_770_);
lean_ctor_set(v___x_797_, 0, v_body_803_);
v___x_805_ = v___x_797_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_body_803_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_a_770_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
v_a_778_ = v___x_805_;
goto v___jp_777_;
}
}
else
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
lean_dec(v_a_802_);
v___x_807_ = lean_unsigned_to_nat(1u);
v___x_808_ = lean_nat_add(v_a_770_, v___x_807_);
lean_inc_ref(v_f_769_);
v___x_809_ = l_Lean_mkAppRange(v_f_769_, v___x_799_, v___x_808_, v_args_768_);
lean_dec(v___x_808_);
v___x_810_ = l_Lean_Meta_throwFunctionExpected___redArg(v___x_809_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
if (lean_obj_tag(v___x_810_) == 0)
{
lean_object* v___x_812_; 
lean_dec_ref_known(v___x_810_, 1);
if (v_isShared_798_ == 0)
{
v___x_812_ = v___x_797_;
goto v_reusejp_811_;
}
else
{
lean_object* v_reuseFailAlloc_813_; 
v_reuseFailAlloc_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_813_, 0, v_fst_784_);
lean_ctor_set(v_reuseFailAlloc_813_, 1, v_snd_795_);
v___x_812_ = v_reuseFailAlloc_813_;
goto v_reusejp_811_;
}
v_reusejp_811_:
{
v_a_778_ = v___x_812_;
goto v___jp_777_;
}
}
else
{
lean_object* v_a_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_821_; 
lean_del_object(v___x_797_);
lean_dec(v_snd_795_);
lean_dec(v_fst_784_);
lean_dec(v_a_770_);
lean_dec_ref(v_f_769_);
v_a_814_ = lean_ctor_get(v___x_810_, 0);
v_isSharedCheck_821_ = !lean_is_exclusive(v___x_810_);
if (v_isSharedCheck_821_ == 0)
{
v___x_816_ = v___x_810_;
v_isShared_817_ = v_isSharedCheck_821_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_a_814_);
lean_dec(v___x_810_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_821_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v___x_819_; 
if (v_isShared_817_ == 0)
{
v___x_819_ = v___x_816_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v_a_814_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
}
else
{
lean_object* v_a_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_829_; 
lean_del_object(v___x_797_);
lean_dec(v_snd_795_);
lean_dec(v_fst_784_);
lean_dec(v_a_770_);
lean_dec_ref(v_f_769_);
v_a_822_ = lean_ctor_get(v___x_801_, 0);
v_isSharedCheck_829_ = !lean_is_exclusive(v___x_801_);
if (v_isSharedCheck_829_ == 0)
{
v___x_824_ = v___x_801_;
v_isShared_825_ = v_isSharedCheck_829_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_a_822_);
lean_dec(v___x_801_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_829_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v___x_827_; 
if (v_isShared_825_ == 0)
{
v___x_827_ = v___x_824_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_a_822_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
}
}
}
v___jp_777_:
{
lean_object* v___x_779_; lean_object* v___x_780_; 
v___x_779_ = lean_unsigned_to_nat(1u);
v___x_780_ = lean_nat_add(v_a_770_, v___x_779_);
lean_dec(v_a_770_);
v_a_770_ = v___x_780_;
v_b_771_ = v_a_778_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___redArg___boxed(lean_object* v_upperBound_832_, lean_object* v_args_833_, lean_object* v_f_834_, lean_object* v_a_835_, lean_object* v_b_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
lean_object* v_res_842_; 
v_res_842_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___redArg(v_upperBound_832_, v_args_833_, v_f_834_, v_a_835_, v_b_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_);
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec_ref(v_args_833_);
lean_dec(v_upperBound_832_);
return v_res_842_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferAppType(lean_object* v_f_843_, lean_object* v_args_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_){
_start:
{
lean_object* v___x_850_; 
lean_inc_ref(v_f_843_);
v___x_850_ = lean_infer_type(v_f_843_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
if (lean_obj_tag(v___x_850_) == 0)
{
lean_object* v_a_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v_a_851_ = lean_ctor_get(v___x_850_, 0);
lean_inc(v_a_851_);
lean_dec_ref_known(v___x_850_, 1);
v___x_852_ = lean_array_get_size(v_args_844_);
v___x_853_ = lean_unsigned_to_nat(0u);
v___x_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_854_, 0, v_a_851_);
lean_ctor_set(v___x_854_, 1, v___x_853_);
v___x_855_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___redArg(v___x_852_, v_args_844_, v_f_843_, v___x_853_, v___x_854_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
if (lean_obj_tag(v___x_855_) == 0)
{
lean_object* v_a_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_866_; 
v_a_856_ = lean_ctor_get(v___x_855_, 0);
v_isSharedCheck_866_ = !lean_is_exclusive(v___x_855_);
if (v_isSharedCheck_866_ == 0)
{
v___x_858_ = v___x_855_;
v_isShared_859_ = v_isSharedCheck_866_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_a_856_);
lean_dec(v___x_855_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_866_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v_fst_860_; lean_object* v_snd_861_; lean_object* v___x_862_; lean_object* v___x_864_; 
v_fst_860_ = lean_ctor_get(v_a_856_, 0);
lean_inc(v_fst_860_);
v_snd_861_ = lean_ctor_get(v_a_856_, 1);
lean_inc(v_snd_861_);
lean_dec(v_a_856_);
v___x_862_ = l_Lean_Expr_instantiateBetaRevRange(v_fst_860_, v_snd_861_, v___x_852_, v_args_844_);
lean_dec(v_snd_861_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_862_);
v___x_864_ = v___x_858_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_865_; 
v_reuseFailAlloc_865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_865_, 0, v___x_862_);
v___x_864_ = v_reuseFailAlloc_865_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
return v___x_864_;
}
}
}
else
{
lean_object* v_a_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_874_; 
v_a_867_ = lean_ctor_get(v___x_855_, 0);
v_isSharedCheck_874_ = !lean_is_exclusive(v___x_855_);
if (v_isSharedCheck_874_ == 0)
{
v___x_869_ = v___x_855_;
v_isShared_870_ = v_isSharedCheck_874_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_a_867_);
lean_dec(v___x_855_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_874_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___x_872_; 
if (v_isShared_870_ == 0)
{
v___x_872_ = v___x_869_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v_a_867_);
v___x_872_ = v_reuseFailAlloc_873_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
return v___x_872_;
}
}
}
}
else
{
lean_dec_ref(v_f_843_);
return v___x_850_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferAppType___boxed(lean_object* v_f_875_, lean_object* v_args_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_){
_start:
{
lean_object* v_res_882_; 
v_res_882_ = l_Lean_Meta_inferAppType(v_f_875_, v_args_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_);
lean_dec(v_a_880_);
lean_dec_ref(v_a_879_);
lean_dec(v_a_878_);
lean_dec_ref(v_a_877_);
lean_dec_ref(v_args_876_);
return v_res_882_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0(lean_object* v_upperBound_883_, lean_object* v_args_884_, lean_object* v_f_885_, lean_object* v_inst_886_, lean_object* v_R_887_, lean_object* v_a_888_, lean_object* v_b_889_, lean_object* v_c_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_){
_start:
{
lean_object* v___x_896_; 
v___x_896_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___redArg(v_upperBound_883_, v_args_884_, v_f_885_, v_a_888_, v_b_889_, v___y_891_, v___y_892_, v___y_893_, v___y_894_);
return v___x_896_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0___boxed(lean_object* v_upperBound_897_, lean_object* v_args_898_, lean_object* v_f_899_, lean_object* v_inst_900_, lean_object* v_R_901_, lean_object* v_a_902_, lean_object* v_b_903_, lean_object* v_c_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferAppType_spec__0(v_upperBound_897_, v_args_898_, v_f_899_, v_inst_900_, v_R_901_, v_a_902_, v_b_903_, v_c_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_);
lean_dec(v___y_908_);
lean_dec_ref(v___y_907_);
lean_dec(v___y_906_);
lean_dec_ref(v___y_905_);
lean_dec_ref(v_args_898_);
lean_dec(v_upperBound_897_);
return v_res_910_;
}
}
static lean_object* _init_l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__1(void){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_912_ = ((lean_object*)(l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__0));
v___x_913_ = l_Lean_stringToMessageData(v___x_912_);
return v___x_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels___redArg(lean_object* v_constName_914_, lean_object* v_us_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_921_ = lean_obj_once(&l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__1, &l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__1_once, _init_l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___closed__1);
v___x_922_ = l_Lean_mkConst(v_constName_914_, v_us_915_);
v___x_923_ = l_Lean_MessageData_ofExpr(v___x_922_);
v___x_924_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_924_, 0, v___x_921_);
lean_ctor_set(v___x_924_, 1, v___x_923_);
v___x_925_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_924_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels___redArg___boxed(lean_object* v_constName_926_, lean_object* v_us_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_){
_start:
{
lean_object* v_res_933_; 
v_res_933_ = l_Lean_Meta_throwIncorrectNumberOfLevels___redArg(v_constName_926_, v_us_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_);
lean_dec(v_a_931_);
lean_dec_ref(v_a_930_);
lean_dec(v_a_929_);
lean_dec_ref(v_a_928_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels(lean_object* v_00_u03b1_934_, lean_object* v_constName_935_, lean_object* v_us_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_){
_start:
{
lean_object* v___x_942_; 
v___x_942_ = l_Lean_Meta_throwIncorrectNumberOfLevels___redArg(v_constName_935_, v_us_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwIncorrectNumberOfLevels___boxed(lean_object* v_00_u03b1_943_, lean_object* v_constName_944_, lean_object* v_us_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_){
_start:
{
lean_object* v_res_951_; 
v_res_951_ = l_Lean_Meta_throwIncorrectNumberOfLevels(v_00_u03b1_943_, v_constName_944_, v_us_945_, v_a_946_, v_a_947_, v_a_948_, v_a_949_);
lean_dec(v_a_949_);
lean_dec_ref(v_a_948_);
lean_dec(v_a_947_);
lean_dec_ref(v_a_946_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_ref_952_, lean_object* v_msg_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_){
_start:
{
lean_object* v_toCold_959_; lean_object* v_currRecDepth_960_; lean_object* v_ref_961_; uint16_t v_optionFlags_962_; uint8_t v_suppressElabErrors_963_; uint8_t v_checkDeprecated_964_; uint8_t v_isRecordingDeps_965_; lean_object* v_ref_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v_toCold_959_ = lean_ctor_get(v___y_956_, 0);
v_currRecDepth_960_ = lean_ctor_get(v___y_956_, 1);
v_ref_961_ = lean_ctor_get(v___y_956_, 2);
v_optionFlags_962_ = lean_ctor_get_uint16(v___y_956_, sizeof(void*)*3);
v_suppressElabErrors_963_ = lean_ctor_get_uint8(v___y_956_, sizeof(void*)*3 + 2);
v_checkDeprecated_964_ = lean_ctor_get_uint8(v___y_956_, sizeof(void*)*3 + 3);
v_isRecordingDeps_965_ = lean_ctor_get_uint8(v___y_956_, sizeof(void*)*3 + 4);
v_ref_966_ = l_Lean_replaceRef(v_ref_952_, v_ref_961_);
lean_inc(v_currRecDepth_960_);
lean_inc_ref(v_toCold_959_);
v___x_967_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_967_, 0, v_toCold_959_);
lean_ctor_set(v___x_967_, 1, v_currRecDepth_960_);
lean_ctor_set(v___x_967_, 2, v_ref_966_);
lean_ctor_set_uint16(v___x_967_, sizeof(void*)*3, v_optionFlags_962_);
lean_ctor_set_uint8(v___x_967_, sizeof(void*)*3 + 2, v_suppressElabErrors_963_);
lean_ctor_set_uint8(v___x_967_, sizeof(void*)*3 + 3, v_checkDeprecated_964_);
lean_ctor_set_uint8(v___x_967_, sizeof(void*)*3 + 4, v_isRecordingDeps_965_);
v___x_968_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v_msg_953_, v___y_954_, v___y_955_, v___x_967_, v___y_957_);
lean_dec_ref_known(v___x_967_, 3);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_ref_969_, lean_object* v_msg_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
lean_object* v_res_976_; 
v_res_976_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_969_, v_msg_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec(v_ref_969_);
return v_res_976_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_977_; 
v___x_977_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_977_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_978_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0);
v___x_979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_979_, 0, v___x_978_);
return v___x_979_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; 
v___x_980_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1);
v___x_981_ = lean_unsigned_to_nat(0u);
v___x_982_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_982_, 0, v___x_981_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
lean_ctor_set(v___x_982_, 2, v___x_981_);
lean_ctor_set(v___x_982_, 3, v___x_981_);
lean_ctor_set(v___x_982_, 4, v___x_980_);
lean_ctor_set(v___x_982_, 5, v___x_980_);
lean_ctor_set(v___x_982_, 6, v___x_980_);
lean_ctor_set(v___x_982_, 7, v___x_980_);
lean_ctor_set(v___x_982_, 8, v___x_980_);
lean_ctor_set(v___x_982_, 9, v___x_980_);
lean_ctor_set(v___x_982_, 10, v___x_980_);
return v___x_982_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_983_ = lean_unsigned_to_nat(32u);
v___x_984_ = lean_mk_empty_array_with_capacity(v___x_983_);
v___x_985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_985_, 0, v___x_984_);
return v___x_985_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4(void){
_start:
{
size_t v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_986_ = ((size_t)5ULL);
v___x_987_ = lean_unsigned_to_nat(0u);
v___x_988_ = lean_unsigned_to_nat(32u);
v___x_989_ = lean_mk_empty_array_with_capacity(v___x_988_);
v___x_990_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3);
v___x_991_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_991_, 0, v___x_990_);
lean_ctor_set(v___x_991_, 1, v___x_989_);
lean_ctor_set(v___x_991_, 2, v___x_987_);
lean_ctor_set(v___x_991_, 3, v___x_987_);
lean_ctor_set_usize(v___x_991_, 4, v___x_986_);
return v___x_991_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_992_ = lean_box(1);
v___x_993_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4);
v___x_994_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1);
v___x_995_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_995_, 0, v___x_994_);
lean_ctor_set(v___x_995_, 1, v___x_993_);
lean_ctor_set(v___x_995_, 2, v___x_992_);
return v___x_995_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_997_; lean_object* v___x_998_; 
v___x_997_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6));
v___x_998_ = l_Lean_stringToMessageData(v___x_997_);
return v___x_998_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9(void){
_start:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_1000_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8));
v___x_1001_ = l_Lean_stringToMessageData(v___x_1000_);
return v___x_1001_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11(void){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; 
v___x_1003_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10));
v___x_1004_ = l_Lean_stringToMessageData(v___x_1003_);
return v___x_1004_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13(void){
_start:
{
lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1006_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12));
v___x_1007_ = l_Lean_stringToMessageData(v___x_1006_);
return v___x_1007_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15(void){
_start:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1009_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14));
v___x_1010_ = l_Lean_stringToMessageData(v___x_1009_);
return v___x_1010_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17(void){
_start:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1012_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16));
v___x_1013_ = l_Lean_stringToMessageData(v___x_1012_);
return v___x_1013_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19(void){
_start:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1015_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18));
v___x_1016_ = l_Lean_stringToMessageData(v___x_1015_);
return v___x_1016_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21(void){
_start:
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
v___x_1018_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20));
v___x_1019_ = l_Lean_stringToMessageData(v___x_1018_);
return v___x_1019_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23(void){
_start:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; 
v___x_1021_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22));
v___x_1022_ = l_Lean_stringToMessageData(v___x_1021_);
return v___x_1022_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25(void){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1024_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24));
v___x_1025_ = l_Lean_stringToMessageData(v___x_1024_);
return v___x_1025_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27(void){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26));
v___x_1028_ = l_Lean_stringToMessageData(v___x_1027_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_msg_1029_, lean_object* v_declHint_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v_env_1035_; uint8_t v___x_1036_; 
v___x_1033_ = lean_box(0);
v___x_1034_ = lean_st_ref_get(v___y_1031_);
v_env_1035_ = lean_ctor_get(v___x_1034_, 0);
lean_inc_ref(v_env_1035_);
lean_dec(v___x_1034_);
v___x_1036_ = l_Lean_Name_isAnonymous(v_declHint_1030_);
if (v___x_1036_ == 0)
{
uint8_t v_isExporting_1037_; 
v_isExporting_1037_ = lean_ctor_get_uint8(v_env_1035_, sizeof(void*)*13);
if (v_isExporting_1037_ == 0)
{
lean_object* v___x_1038_; 
lean_dec_ref(v_env_1035_);
lean_dec(v_declHint_1030_);
v___x_1038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1038_, 0, v_msg_1029_);
return v___x_1038_;
}
else
{
lean_object* v___x_1039_; uint8_t v___x_1040_; 
lean_inc_ref(v_env_1035_);
v___x_1039_ = l_Lean_Environment_setExporting(v_env_1035_, v___x_1036_);
lean_inc(v_declHint_1030_);
lean_inc_ref(v___x_1039_);
v___x_1040_ = l_Lean_Environment_contains(v___x_1039_, v_declHint_1030_, v_isExporting_1037_);
if (v___x_1040_ == 0)
{
lean_object* v___x_1041_; 
lean_dec_ref(v___x_1039_);
lean_dec_ref(v_env_1035_);
lean_dec(v_declHint_1030_);
v___x_1041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1041_, 0, v_msg_1029_);
return v___x_1041_;
}
else
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v_c_1047_; lean_object* v___x_1048_; 
v___x_1042_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2);
v___x_1043_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5);
v___x_1044_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1039_);
v___x_1045_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1039_);
lean_ctor_set(v___x_1045_, 1, v___x_1042_);
lean_ctor_set(v___x_1045_, 2, v___x_1043_);
lean_ctor_set(v___x_1045_, 3, v___x_1044_);
lean_inc(v_declHint_1030_);
v___x_1046_ = l_Lean_MessageData_ofConstName(v_declHint_1030_, v___x_1036_);
v_c_1047_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_1047_, 0, v___x_1045_);
lean_ctor_set(v_c_1047_, 1, v___x_1046_);
v___x_1048_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1039_, v_declHint_1030_);
lean_dec_ref(v___x_1039_);
if (lean_obj_tag(v___x_1048_) == 0)
{
lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; 
lean_dec_ref(v_env_1035_);
lean_dec(v_declHint_1030_);
v___x_1049_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7);
v___x_1050_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1050_, 0, v___x_1049_);
lean_ctor_set(v___x_1050_, 1, v_c_1047_);
v___x_1051_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9);
v___x_1052_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1050_);
lean_ctor_set(v___x_1052_, 1, v___x_1051_);
v___x_1053_ = l_Lean_MessageData_note(v___x_1052_);
v___x_1054_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1054_, 0, v_msg_1029_);
lean_ctor_set(v___x_1054_, 1, v___x_1053_);
v___x_1055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1055_, 0, v___x_1054_);
return v___x_1055_;
}
else
{
lean_object* v_val_1056_; lean_object* v___x_1058_; uint8_t v_isShared_1059_; uint8_t v_isSharedCheck_1109_; 
v_val_1056_ = lean_ctor_get(v___x_1048_, 0);
v_isSharedCheck_1109_ = !lean_is_exclusive(v___x_1048_);
if (v_isSharedCheck_1109_ == 0)
{
v___x_1058_ = v___x_1048_;
v_isShared_1059_ = v_isSharedCheck_1109_;
goto v_resetjp_1057_;
}
else
{
lean_inc(v_val_1056_);
lean_dec(v___x_1048_);
v___x_1058_ = lean_box(0);
v_isShared_1059_ = v_isSharedCheck_1109_;
goto v_resetjp_1057_;
}
v_resetjp_1057_:
{
lean_object* v___x_1060_; lean_object* v_modules_1061_; lean_object* v_moduleNames_1062_; lean_object* v_mod_1063_; uint8_t v___x_1078_; 
v___x_1060_ = l_Lean_Environment_header(v_env_1035_);
lean_dec_ref(v_env_1035_);
v_modules_1061_ = lean_ctor_get(v___x_1060_, 3);
lean_inc_ref(v_modules_1061_);
v_moduleNames_1062_ = lean_ctor_get(v___x_1060_, 4);
lean_inc_ref(v_moduleNames_1062_);
lean_dec_ref(v___x_1060_);
v_mod_1063_ = lean_array_get(v___x_1033_, v_moduleNames_1062_, v_val_1056_);
lean_dec_ref(v_moduleNames_1062_);
v___x_1078_ = l_Lean_isPrivateName(v_declHint_1030_);
lean_dec(v_declHint_1030_);
if (v___x_1078_ == 0)
{
lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1079_ = lean_array_get_size(v_modules_1061_);
v___x_1080_ = lean_nat_dec_lt(v_val_1056_, v___x_1079_);
if (v___x_1080_ == 0)
{
lean_dec_ref(v_modules_1061_);
lean_dec(v_val_1056_);
goto v___jp_1064_;
}
else
{
lean_object* v___x_1081_; lean_object* v_toImport_1082_; uint8_t v_isExported_1083_; 
v___x_1081_ = lean_array_fget(v_modules_1061_, v_val_1056_);
lean_dec(v_val_1056_);
lean_dec_ref(v_modules_1061_);
v_toImport_1082_ = lean_ctor_get(v___x_1081_, 0);
lean_inc_ref(v_toImport_1082_);
lean_dec(v___x_1081_);
v_isExported_1083_ = lean_ctor_get_uint8(v_toImport_1082_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1082_);
if (v_isExported_1083_ == 0)
{
goto v___jp_1064_;
}
else
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
lean_del_object(v___x_1058_);
v___x_1084_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17);
v___x_1085_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1085_, 0, v___x_1084_);
lean_ctor_set(v___x_1085_, 1, v_c_1047_);
v___x_1086_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19);
v___x_1087_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1085_);
lean_ctor_set(v___x_1087_, 1, v___x_1086_);
v___x_1088_ = l_Lean_MessageData_ofName(v_mod_1063_);
lean_inc_ref(v___x_1088_);
v___x_1089_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1087_);
lean_ctor_set(v___x_1089_, 1, v___x_1088_);
v___x_1090_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21);
v___x_1091_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1091_, 0, v___x_1089_);
lean_ctor_set(v___x_1091_, 1, v___x_1090_);
v___x_1092_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1091_);
lean_ctor_set(v___x_1092_, 1, v___x_1088_);
v___x_1093_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23);
v___x_1094_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1092_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
v___x_1095_ = l_Lean_MessageData_note(v___x_1094_);
v___x_1096_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1096_, 0, v_msg_1029_);
lean_ctor_set(v___x_1096_, 1, v___x_1095_);
v___x_1097_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1096_);
return v___x_1097_;
}
}
}
else
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
lean_dec_ref(v_modules_1061_);
lean_del_object(v___x_1058_);
lean_dec(v_val_1056_);
v___x_1098_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7);
v___x_1099_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1098_);
lean_ctor_set(v___x_1099_, 1, v_c_1047_);
v___x_1100_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25);
v___x_1101_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1099_);
lean_ctor_set(v___x_1101_, 1, v___x_1100_);
v___x_1102_ = l_Lean_MessageData_ofName(v_mod_1063_);
v___x_1103_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1103_, 0, v___x_1101_);
lean_ctor_set(v___x_1103_, 1, v___x_1102_);
v___x_1104_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27);
v___x_1105_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1105_, 0, v___x_1103_);
lean_ctor_set(v___x_1105_, 1, v___x_1104_);
v___x_1106_ = l_Lean_MessageData_note(v___x_1105_);
v___x_1107_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1107_, 0, v_msg_1029_);
lean_ctor_set(v___x_1107_, 1, v___x_1106_);
v___x_1108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
return v___x_1108_;
}
v___jp_1064_:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1076_; 
v___x_1065_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11);
v___x_1066_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
lean_ctor_set(v___x_1066_, 1, v_c_1047_);
v___x_1067_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13);
v___x_1068_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1068_, 0, v___x_1066_);
lean_ctor_set(v___x_1068_, 1, v___x_1067_);
v___x_1069_ = l_Lean_MessageData_ofName(v_mod_1063_);
v___x_1070_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1070_, 0, v___x_1068_);
lean_ctor_set(v___x_1070_, 1, v___x_1069_);
v___x_1071_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15);
v___x_1072_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1072_, 0, v___x_1070_);
lean_ctor_set(v___x_1072_, 1, v___x_1071_);
v___x_1073_ = l_Lean_MessageData_note(v___x_1072_);
v___x_1074_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1074_, 0, v_msg_1029_);
lean_ctor_set(v___x_1074_, 1, v___x_1073_);
if (v_isShared_1059_ == 0)
{
lean_ctor_set_tag(v___x_1058_, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1074_);
v___x_1076_ = v___x_1058_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v___x_1074_);
v___x_1076_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
return v___x_1076_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1110_; 
lean_dec_ref(v_env_1035_);
lean_dec(v_declHint_1030_);
v___x_1110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1110_, 0, v_msg_1029_);
return v___x_1110_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_msg_1111_, lean_object* v_declHint_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_){
_start:
{
lean_object* v_res_1115_; 
v_res_1115_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_1111_, v_declHint_1112_, v___y_1113_);
lean_dec(v___y_1113_);
return v_res_1115_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_msg_1116_, lean_object* v_declHint_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_){
_start:
{
lean_object* v___x_1123_; lean_object* v_a_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1133_; 
v___x_1123_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_1116_, v_declHint_1117_, v___y_1121_);
v_a_1124_ = lean_ctor_get(v___x_1123_, 0);
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1126_ = v___x_1123_;
v_isShared_1127_ = v_isSharedCheck_1133_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_a_1124_);
lean_dec(v___x_1123_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1133_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1131_; 
v___x_1128_ = l_Lean_unknownIdentifierMessageTag;
v___x_1129_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1128_);
lean_ctor_set(v___x_1129_, 1, v_a_1124_);
if (v_isShared_1127_ == 0)
{
lean_ctor_set(v___x_1126_, 0, v___x_1129_);
v___x_1131_ = v___x_1126_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_msg_1134_, lean_object* v_declHint_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_){
_start:
{
lean_object* v_res_1141_; 
v_res_1141_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3(v_msg_1134_, v_declHint_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
return v_res_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_ref_1142_, lean_object* v_msg_1143_, lean_object* v_declHint_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
lean_object* v___x_1150_; lean_object* v_a_1151_; lean_object* v___x_1152_; 
v___x_1150_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3(v_msg_1143_, v_declHint_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_);
v_a_1151_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_a_1151_);
lean_dec_ref(v___x_1150_);
v___x_1152_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_1142_, v_a_1151_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_ref_1153_, lean_object* v_msg_1154_, lean_object* v_declHint_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1153_, v_msg_1154_, v_declHint_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_);
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
lean_dec(v_ref_1153_);
return v_res_1161_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1163_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_1164_ = l_Lean_stringToMessageData(v___x_1163_);
return v___x_1164_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__2));
v___x_1167_ = l_Lean_stringToMessageData(v___x_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_1168_, lean_object* v_constName_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
lean_object* v___x_1175_; uint8_t v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1175_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_1176_ = 0;
lean_inc(v_constName_1169_);
v___x_1177_ = l_Lean_MessageData_ofConstName(v_constName_1169_, v___x_1176_);
v___x_1178_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1178_, 0, v___x_1175_);
lean_ctor_set(v___x_1178_, 1, v___x_1177_);
v___x_1179_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___closed__3);
v___x_1180_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1180_, 0, v___x_1178_);
lean_ctor_set(v___x_1180_, 1, v___x_1179_);
v___x_1181_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1168_, v___x_1180_, v_constName_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1182_, lean_object* v_constName_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
lean_object* v_res_1189_; 
v_res_1189_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg(v_ref_1182_, v_constName_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v_ref_1182_);
return v_res_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___redArg(lean_object* v_constName_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_){
_start:
{
lean_object* v_ref_1196_; lean_object* v___x_1197_; 
v_ref_1196_ = lean_ctor_get(v___y_1193_, 2);
v___x_1197_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg(v_ref_1196_, v_constName_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
lean_object* v_res_1204_; 
v_res_1204_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___redArg(v_constName_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
return v_res_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0(lean_object* v_constName_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
lean_object* v___x_1211_; lean_object* v_env_1212_; uint8_t v___x_1213_; lean_object* v___x_1214_; 
v___x_1211_ = lean_st_ref_get(v___y_1209_);
v_env_1212_ = lean_ctor_get(v___x_1211_, 0);
lean_inc_ref(v_env_1212_);
lean_dec(v___x_1211_);
v___x_1213_ = 0;
lean_inc(v_constName_1205_);
v___x_1214_ = l_Lean_Environment_findConstVal_x3f(v_env_1212_, v_constName_1205_, v___x_1213_);
if (lean_obj_tag(v___x_1214_) == 0)
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___redArg(v_constName_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
return v___x_1215_;
}
else
{
lean_object* v_val_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1223_; 
lean_dec(v_constName_1205_);
v_val_1216_ = lean_ctor_get(v___x_1214_, 0);
v_isSharedCheck_1223_ = !lean_is_exclusive(v___x_1214_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1218_ = v___x_1214_;
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_val_1216_);
lean_dec(v___x_1214_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1223_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___x_1221_; 
if (v_isShared_1219_ == 0)
{
lean_ctor_set_tag(v___x_1218_, 0);
v___x_1221_ = v___x_1218_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v_val_1216_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0___boxed(lean_object* v_constName_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v_res_1230_; 
v_res_1230_ = l_Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0(v_constName_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec_ref(v___y_1225_);
return v_res_1230_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType(lean_object* v_c_1231_, lean_object* v_us_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_){
_start:
{
lean_object* v___x_1238_; 
lean_inc(v_c_1231_);
v___x_1238_ = l_Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0(v_c_1231_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_);
if (lean_obj_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; lean_object* v_levelParams_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; uint8_t v___x_1243_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
lean_inc(v_a_1239_);
lean_dec_ref_known(v___x_1238_, 1);
v_levelParams_1240_ = lean_ctor_get(v_a_1239_, 1);
v___x_1241_ = l_List_lengthTR___redArg(v_levelParams_1240_);
v___x_1242_ = l_List_lengthTR___redArg(v_us_1232_);
v___x_1243_ = lean_nat_dec_eq(v___x_1241_, v___x_1242_);
lean_dec(v___x_1242_);
lean_dec(v___x_1241_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; 
lean_dec(v_a_1239_);
v___x_1244_ = l_Lean_Meta_throwIncorrectNumberOfLevels___redArg(v_c_1231_, v_us_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_);
return v___x_1244_;
}
else
{
lean_object* v___x_1245_; 
lean_dec(v_c_1231_);
v___x_1245_ = l_Lean_Core_instantiateTypeLevelParams___redArg(v_a_1239_, v_us_1232_, v_a_1236_);
return v___x_1245_;
}
}
else
{
lean_object* v_a_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1253_; 
lean_dec(v_us_1232_);
lean_dec(v_c_1231_);
v_a_1246_ = lean_ctor_get(v___x_1238_, 0);
v_isSharedCheck_1253_ = !lean_is_exclusive(v___x_1238_);
if (v_isSharedCheck_1253_ == 0)
{
v___x_1248_ = v___x_1238_;
v_isShared_1249_ = v_isSharedCheck_1253_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_a_1246_);
lean_dec(v___x_1238_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType___boxed(lean_object* v_c_1254_, lean_object* v_us_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType(v_c_1254_, v_us_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_);
lean_dec(v_a_1259_);
lean_dec_ref(v_a_1258_);
lean_dec(v_a_1257_);
lean_dec_ref(v_a_1256_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0(lean_object* v_00_u03b1_1262_, lean_object* v_constName_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_){
_start:
{
lean_object* v___x_1269_; 
v___x_1269_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___redArg(v_constName_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1270_, lean_object* v_constName_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
lean_object* v_res_1277_; 
v_res_1277_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0(v_00_u03b1_1270_, v_constName_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
return v_res_1277_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1278_, lean_object* v_ref_1279_, lean_object* v_constName_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v___x_1286_; 
v___x_1286_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___redArg(v_ref_1279_, v_constName_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1287_, lean_object* v_ref_1288_, lean_object* v_constName_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1(v_00_u03b1_1287_, v_ref_1288_, v_constName_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v_ref_1288_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1296_, lean_object* v_ref_1297_, lean_object* v_msg_1298_, lean_object* v_declHint_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v___x_1305_; 
v___x_1305_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1297_, v_msg_1298_, v_declHint_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1306_, lean_object* v_ref_1307_, lean_object* v_msg_1308_, lean_object* v_declHint_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
lean_object* v_res_1315_; 
v_res_1315_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1306_, v_ref_1307_, v_msg_1308_, v_declHint_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v_ref_1307_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object* v_msg_1316_, lean_object* v_declHint_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
lean_object* v___x_1323_; 
v___x_1323_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_1316_, v_declHint_1317_, v___y_1321_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_msg_1324_, lean_object* v_declHint_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_res_1331_; 
v_res_1331_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(v_msg_1324_, v_declHint_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
return v_res_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_1332_, lean_object* v_ref_1333_, lean_object* v_msg_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v___x_1340_; 
v___x_1340_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_1333_, v_msg_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
return v___x_1340_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1341_, lean_object* v_ref_1342_, lean_object* v_msg_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0_spec__1_spec__2_spec__4(v_00_u03b1_1341_, v_ref_1342_, v_msg_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_);
lean_dec(v___y_1347_);
lean_dec_ref(v___y_1346_);
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
lean_dec(v_ref_1342_);
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_LevelSubst_apply(lean_object* v_00_u03c3_1350_, lean_object* v_u_1351_){
_start:
{
lean_object* v_paramNames_1352_; lean_object* v_lvls_1353_; uint8_t v___x_1354_; 
v_paramNames_1352_ = lean_ctor_get(v_00_u03c3_1350_, 0);
lean_inc(v_paramNames_1352_);
v_lvls_1353_ = lean_ctor_get(v_00_u03c3_1350_, 1);
lean_inc(v_lvls_1353_);
lean_dec_ref(v_00_u03c3_1350_);
v___x_1354_ = l_List_isEmpty___redArg(v_paramNames_1352_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; 
v___x_1355_ = l_Lean_Level_instantiateParams(v_u_1351_, v_paramNames_1352_, v_lvls_1353_);
return v___x_1355_;
}
else
{
lean_dec(v_lvls_1353_);
lean_dec(v_paramNames_1352_);
return v_u_1351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_LevelSubst_applyList(lean_object* v_00_u03c3_1356_, lean_object* v_us_1357_){
_start:
{
lean_object* v_paramNames_1358_; uint8_t v___x_1359_; 
v_paramNames_1358_ = lean_ctor_get(v_00_u03c3_1356_, 0);
v___x_1359_ = l_List_isEmpty___redArg(v_paramNames_1358_);
if (v___x_1359_ == 0)
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; 
v___x_1360_ = lean_alloc_closure((void*)(l___private_Lean_Meta_InferType_0__Lean_Meta_LevelSubst_apply), 2, 1);
lean_closure_set(v___x_1360_, 0, v_00_u03c3_1356_);
v___x_1361_ = lean_box(0);
v___x_1362_ = l_List_mapTR_loop___redArg(v___x_1360_, v_us_1357_, v___x_1361_);
return v___x_1362_;
}
else
{
lean_dec_ref(v_00_u03c3_1356_);
return v_us_1357_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(lean_object* v_c_1363_, lean_object* v_us_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_){
_start:
{
lean_object* v___x_1370_; 
lean_inc(v_c_1363_);
v___x_1370_ = l_Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0(v_c_1363_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_);
if (lean_obj_tag(v___x_1370_) == 0)
{
lean_object* v_a_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1386_; 
v_a_1371_ = lean_ctor_get(v___x_1370_, 0);
v_isSharedCheck_1386_ = !lean_is_exclusive(v___x_1370_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1373_ = v___x_1370_;
v_isShared_1374_ = v_isSharedCheck_1386_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_a_1371_);
lean_dec(v___x_1370_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1386_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v_levelParams_1375_; lean_object* v_type_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; uint8_t v___x_1379_; 
v_levelParams_1375_ = lean_ctor_get(v_a_1371_, 1);
lean_inc(v_levelParams_1375_);
v_type_1376_ = lean_ctor_get(v_a_1371_, 2);
lean_inc_ref(v_type_1376_);
lean_dec(v_a_1371_);
v___x_1377_ = l_List_lengthTR___redArg(v_levelParams_1375_);
v___x_1378_ = l_List_lengthTR___redArg(v_us_1364_);
v___x_1379_ = lean_nat_dec_eq(v___x_1377_, v___x_1378_);
lean_dec(v___x_1378_);
lean_dec(v___x_1377_);
if (v___x_1379_ == 0)
{
lean_object* v___x_1380_; 
lean_dec_ref(v_type_1376_);
lean_dec(v_levelParams_1375_);
lean_del_object(v___x_1373_);
v___x_1380_ = l_Lean_Meta_throwIncorrectNumberOfLevels___redArg(v_c_1363_, v_us_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_);
return v___x_1380_;
}
else
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1384_; 
lean_dec(v_c_1363_);
v___x_1381_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1381_, 0, v_levelParams_1375_);
lean_ctor_set(v___x_1381_, 1, v_us_1364_);
v___x_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1382_, 0, v_type_1376_);
lean_ctor_set(v___x_1382_, 1, v___x_1381_);
if (v_isShared_1374_ == 0)
{
lean_ctor_set(v___x_1373_, 0, v___x_1382_);
v___x_1384_ = v___x_1373_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v___x_1382_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
}
}
else
{
lean_object* v_a_1387_; lean_object* v___x_1389_; uint8_t v_isShared_1390_; uint8_t v_isSharedCheck_1394_; 
lean_dec(v_us_1364_);
lean_dec(v_c_1363_);
v_a_1387_ = lean_ctor_get(v___x_1370_, 0);
v_isSharedCheck_1394_ = !lean_is_exclusive(v___x_1370_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1389_ = v___x_1370_;
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
else
{
lean_inc(v_a_1387_);
lean_dec(v___x_1370_);
v___x_1389_ = lean_box(0);
v_isShared_1390_ = v_isSharedCheck_1394_;
goto v_resetjp_1388_;
}
v_resetjp_1388_:
{
lean_object* v___x_1392_; 
if (v_isShared_1390_ == 0)
{
v___x_1392_ = v___x_1389_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_a_1387_);
v___x_1392_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
return v___x_1392_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy___boxed(lean_object* v_c_1395_, lean_object* v_us_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_){
_start:
{
lean_object* v_res_1402_; 
v_res_1402_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(v_c_1395_, v_us_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_);
lean_dec(v_a_1400_);
lean_dec_ref(v_a_1399_);
lean_dec(v_a_1398_);
lean_dec_ref(v_a_1397_);
return v_res_1402_;
}
}
static lean_object* _init_l_Lean_Meta_inferProjType___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1404_; lean_object* v___x_1405_; 
v___x_1404_ = ((lean_object*)(l_Lean_Meta_inferProjType___lam__0___closed__0));
v___x_1405_ = l_Lean_stringToMessageData(v___x_1404_);
return v___x_1405_;
}
}
static lean_object* _init_l_Lean_Meta_inferProjType___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1407_ = ((lean_object*)(l_Lean_Meta_inferProjType___lam__0___closed__2));
v___x_1408_ = l_Lean_stringToMessageData(v___x_1407_);
return v___x_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferProjType___lam__0(lean_object* v_structName_1409_, lean_object* v_idx_1410_, lean_object* v_e_1411_, lean_object* v_a_1412_, lean_object* v_00_u03b1_1413_, lean_object* v_x_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1420_ = lean_obj_once(&l_Lean_Meta_inferProjType___lam__0___closed__1, &l_Lean_Meta_inferProjType___lam__0___closed__1_once, _init_l_Lean_Meta_inferProjType___lam__0___closed__1);
v___x_1421_ = l_Lean_mkProj(v_structName_1409_, v_idx_1410_, v_e_1411_);
v___x_1422_ = l_Lean_indentExpr(v___x_1421_);
v___x_1423_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1423_, 0, v___x_1420_);
lean_ctor_set(v___x_1423_, 1, v___x_1422_);
v___x_1424_ = lean_obj_once(&l_Lean_Meta_inferProjType___lam__0___closed__3, &l_Lean_Meta_inferProjType___lam__0___closed__3_once, _init_l_Lean_Meta_inferProjType___lam__0___closed__3);
v___x_1425_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1423_);
lean_ctor_set(v___x_1425_, 1, v___x_1424_);
v___x_1426_ = l_Lean_indentExpr(v_a_1412_);
v___x_1427_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1427_, 0, v___x_1425_);
lean_ctor_set(v___x_1427_, 1, v___x_1426_);
v___x_1428_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_1427_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
return v___x_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferProjType___lam__0___boxed(lean_object* v_structName_1429_, lean_object* v_idx_1430_, lean_object* v_e_1431_, lean_object* v_a_1432_, lean_object* v_00_u03b1_1433_, lean_object* v_x_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_){
_start:
{
lean_object* v_res_1440_; 
v_res_1440_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1429_, v_idx_1430_, v_e_1431_, v_a_1432_, v_00_u03b1_1433_, v_x_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
return v_res_1440_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___redArg(lean_object* v_upperBound_1441_, lean_object* v_structName_1442_, lean_object* v_e_1443_, lean_object* v_idx_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_b_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
lean_object* v_a_1454_; uint8_t v___x_1458_; 
v___x_1458_ = lean_nat_dec_lt(v_a_1446_, v_upperBound_1441_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; 
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
lean_dec(v_idx_1444_);
lean_dec_ref(v_e_1443_);
lean_dec(v_structName_1442_);
v___x_1459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1459_, 0, v_b_1447_);
return v___x_1459_;
}
else
{
lean_object* v___x_1460_; 
v___x_1460_ = lean_whnf(v_b_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
if (lean_obj_tag(v___x_1460_) == 0)
{
lean_object* v_a_1461_; 
v_a_1461_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_a_1461_);
lean_dec_ref_known(v___x_1460_, 1);
if (lean_obj_tag(v_a_1461_) == 7)
{
lean_object* v_body_1462_; uint8_t v___x_1463_; 
v_body_1462_ = lean_ctor_get(v_a_1461_, 2);
lean_inc_ref(v_body_1462_);
lean_dec_ref_known(v_a_1461_, 3);
v___x_1463_ = l_Lean_Expr_hasLooseBVars(v_body_1462_);
if (v___x_1463_ == 0)
{
v_a_1454_ = v_body_1462_;
goto v___jp_1453_;
}
else
{
lean_object* v___x_1464_; lean_object* v___x_1465_; 
lean_inc_ref(v_e_1443_);
lean_inc(v_a_1446_);
lean_inc(v_structName_1442_);
v___x_1464_ = l_Lean_mkProj(v_structName_1442_, v_a_1446_, v_e_1443_);
v___x_1465_ = lean_expr_instantiate1(v_body_1462_, v___x_1464_);
lean_dec_ref(v___x_1464_);
lean_dec_ref(v_body_1462_);
v_a_1454_ = v___x_1465_;
goto v___jp_1453_;
}
}
else
{
lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___x_1466_ = lean_obj_once(&l_Lean_Meta_inferProjType___lam__0___closed__1, &l_Lean_Meta_inferProjType___lam__0___closed__1_once, _init_l_Lean_Meta_inferProjType___lam__0___closed__1);
lean_inc_ref(v_e_1443_);
lean_inc(v_idx_1444_);
lean_inc(v_structName_1442_);
v___x_1467_ = l_Lean_mkProj(v_structName_1442_, v_idx_1444_, v_e_1443_);
v___x_1468_ = l_Lean_indentExpr(v___x_1467_);
v___x_1469_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1469_, 0, v___x_1466_);
lean_ctor_set(v___x_1469_, 1, v___x_1468_);
v___x_1470_ = lean_obj_once(&l_Lean_Meta_inferProjType___lam__0___closed__3, &l_Lean_Meta_inferProjType___lam__0___closed__3_once, _init_l_Lean_Meta_inferProjType___lam__0___closed__3);
v___x_1471_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1471_, 0, v___x_1469_);
lean_ctor_set(v___x_1471_, 1, v___x_1470_);
lean_inc_ref(v_a_1445_);
v___x_1472_ = l_Lean_indentExpr(v_a_1445_);
v___x_1473_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1471_);
lean_ctor_set(v___x_1473_, 1, v___x_1472_);
v___x_1474_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_1473_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
if (lean_obj_tag(v___x_1474_) == 0)
{
lean_dec_ref_known(v___x_1474_, 1);
v_a_1454_ = v_a_1461_;
goto v___jp_1453_;
}
else
{
lean_object* v_a_1475_; lean_object* v___x_1477_; uint8_t v_isShared_1478_; uint8_t v_isSharedCheck_1482_; 
lean_dec(v_a_1461_);
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
lean_dec(v_idx_1444_);
lean_dec_ref(v_e_1443_);
lean_dec(v_structName_1442_);
v_a_1475_ = lean_ctor_get(v___x_1474_, 0);
v_isSharedCheck_1482_ = !lean_is_exclusive(v___x_1474_);
if (v_isSharedCheck_1482_ == 0)
{
v___x_1477_ = v___x_1474_;
v_isShared_1478_ = v_isSharedCheck_1482_;
goto v_resetjp_1476_;
}
else
{
lean_inc(v_a_1475_);
lean_dec(v___x_1474_);
v___x_1477_ = lean_box(0);
v_isShared_1478_ = v_isSharedCheck_1482_;
goto v_resetjp_1476_;
}
v_resetjp_1476_:
{
lean_object* v___x_1480_; 
if (v_isShared_1478_ == 0)
{
v___x_1480_ = v___x_1477_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v_a_1475_);
v___x_1480_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
return v___x_1480_;
}
}
}
}
}
else
{
lean_dec(v_a_1446_);
lean_dec_ref(v_a_1445_);
lean_dec(v_idx_1444_);
lean_dec_ref(v_e_1443_);
lean_dec(v_structName_1442_);
return v___x_1460_;
}
}
v___jp_1453_:
{
lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1455_ = lean_unsigned_to_nat(1u);
v___x_1456_ = lean_nat_add(v_a_1446_, v___x_1455_);
lean_dec(v_a_1446_);
v_a_1446_ = v___x_1456_;
v_b_1447_ = v_a_1454_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___redArg___boxed(lean_object* v_upperBound_1483_, lean_object* v_structName_1484_, lean_object* v_e_1485_, lean_object* v_idx_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_b_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___redArg(v_upperBound_1483_, v_structName_1484_, v_e_1485_, v_idx_1486_, v_a_1487_, v_a_1488_, v_b_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_);
lean_dec(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec(v_upperBound_1483_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___redArg(lean_object* v_upperBound_1496_, lean_object* v_structName_1497_, lean_object* v_e_1498_, lean_object* v_idx_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_b_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_){
_start:
{
lean_object* v_a_1509_; uint8_t v___x_1513_; 
v___x_1513_ = lean_nat_dec_lt(v_a_1501_, v_upperBound_1496_);
if (v___x_1513_ == 0)
{
lean_object* v___x_1514_; 
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_idx_1499_);
lean_dec_ref(v_e_1498_);
lean_dec(v_structName_1497_);
v___x_1514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1514_, 0, v_b_1502_);
return v___x_1514_;
}
else
{
lean_object* v___x_1515_; 
v___x_1515_ = lean_whnf(v_b_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
if (lean_obj_tag(v___x_1515_) == 0)
{
lean_object* v_a_1516_; 
v_a_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc(v_a_1516_);
lean_dec_ref_known(v___x_1515_, 1);
if (lean_obj_tag(v_a_1516_) == 7)
{
lean_object* v_body_1517_; uint8_t v___x_1518_; 
v_body_1517_ = lean_ctor_get(v_a_1516_, 2);
lean_inc_ref(v_body_1517_);
lean_dec_ref_known(v_a_1516_, 3);
v___x_1518_ = l_Lean_Expr_hasLooseBVars(v_body_1517_);
if (v___x_1518_ == 0)
{
v_a_1509_ = v_body_1517_;
goto v___jp_1508_;
}
else
{
lean_object* v___x_1519_; lean_object* v___x_1520_; 
lean_inc_ref(v_e_1498_);
lean_inc(v_a_1501_);
lean_inc(v_structName_1497_);
v___x_1519_ = l_Lean_mkProj(v_structName_1497_, v_a_1501_, v_e_1498_);
v___x_1520_ = lean_expr_instantiate1(v_body_1517_, v___x_1519_);
lean_dec_ref(v___x_1519_);
lean_dec_ref(v_body_1517_);
v_a_1509_ = v___x_1520_;
goto v___jp_1508_;
}
}
else
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1521_ = lean_obj_once(&l_Lean_Meta_inferProjType___lam__0___closed__1, &l_Lean_Meta_inferProjType___lam__0___closed__1_once, _init_l_Lean_Meta_inferProjType___lam__0___closed__1);
lean_inc_ref(v_e_1498_);
lean_inc(v_idx_1499_);
lean_inc(v_structName_1497_);
v___x_1522_ = l_Lean_mkProj(v_structName_1497_, v_idx_1499_, v_e_1498_);
v___x_1523_ = l_Lean_indentExpr(v___x_1522_);
v___x_1524_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1521_);
lean_ctor_set(v___x_1524_, 1, v___x_1523_);
v___x_1525_ = lean_obj_once(&l_Lean_Meta_inferProjType___lam__0___closed__3, &l_Lean_Meta_inferProjType___lam__0___closed__3_once, _init_l_Lean_Meta_inferProjType___lam__0___closed__3);
v___x_1526_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1524_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
lean_inc_ref(v_a_1500_);
v___x_1527_ = l_Lean_indentExpr(v_a_1500_);
v___x_1528_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1526_);
lean_ctor_set(v___x_1528_, 1, v___x_1527_);
v___x_1529_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_1528_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
if (lean_obj_tag(v___x_1529_) == 0)
{
lean_dec_ref_known(v___x_1529_, 1);
v_a_1509_ = v_a_1516_;
goto v___jp_1508_;
}
else
{
lean_object* v_a_1530_; lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1537_; 
lean_dec(v_a_1516_);
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_idx_1499_);
lean_dec_ref(v_e_1498_);
lean_dec(v_structName_1497_);
v_a_1530_ = lean_ctor_get(v___x_1529_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v___x_1529_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1532_ = v___x_1529_;
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
else
{
lean_inc(v_a_1530_);
lean_dec(v___x_1529_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v___x_1535_; 
if (v_isShared_1533_ == 0)
{
v___x_1535_ = v___x_1532_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v_a_1530_);
v___x_1535_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
return v___x_1535_;
}
}
}
}
}
else
{
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_idx_1499_);
lean_dec_ref(v_e_1498_);
lean_dec(v_structName_1497_);
return v___x_1515_;
}
}
v___jp_1508_:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1510_ = lean_unsigned_to_nat(1u);
v___x_1511_ = lean_nat_add(v_a_1501_, v___x_1510_);
lean_dec(v_a_1501_);
v___x_1512_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___redArg(v_upperBound_1496_, v_structName_1497_, v_e_1498_, v_idx_1499_, v_a_1500_, v___x_1511_, v_a_1509_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
return v___x_1512_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___redArg___boxed(lean_object* v_upperBound_1538_, lean_object* v_structName_1539_, lean_object* v_e_1540_, lean_object* v_idx_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_b_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
lean_object* v_res_1550_; 
v_res_1550_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___redArg(v_upperBound_1538_, v_structName_1539_, v_e_1540_, v_idx_1541_, v_a_1542_, v_a_1543_, v_b_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_);
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
lean_dec(v_upperBound_1538_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_inferProjType_spec__0(lean_object* v_constName_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
lean_object* v___x_1557_; lean_object* v_env_1558_; uint8_t v___x_1559_; lean_object* v___x_1560_; 
v___x_1557_ = lean_st_ref_get(v___y_1555_);
v_env_1558_ = lean_ctor_get(v___x_1557_, 0);
lean_inc_ref(v_env_1558_);
lean_dec(v___x_1557_);
v___x_1559_ = 0;
lean_inc(v_constName_1551_);
v___x_1560_ = l_Lean_Environment_find_x3f(v_env_1558_, v_constName_1551_, v___x_1559_);
if (lean_obj_tag(v___x_1560_) == 0)
{
lean_object* v___x_1561_; 
v___x_1561_ = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferConstType_spec__0_spec__0___redArg(v_constName_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_);
return v___x_1561_;
}
else
{
lean_object* v_val_1562_; lean_object* v___x_1564_; uint8_t v_isShared_1565_; uint8_t v_isSharedCheck_1569_; 
lean_dec(v_constName_1551_);
v_val_1562_ = lean_ctor_get(v___x_1560_, 0);
v_isSharedCheck_1569_ = !lean_is_exclusive(v___x_1560_);
if (v_isSharedCheck_1569_ == 0)
{
v___x_1564_ = v___x_1560_;
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
else
{
lean_inc(v_val_1562_);
lean_dec(v___x_1560_);
v___x_1564_ = lean_box(0);
v_isShared_1565_ = v_isSharedCheck_1569_;
goto v_resetjp_1563_;
}
v_resetjp_1563_:
{
lean_object* v___x_1567_; 
if (v_isShared_1565_ == 0)
{
lean_ctor_set_tag(v___x_1564_, 0);
v___x_1567_ = v___x_1564_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_val_1562_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
return v___x_1567_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_inferProjType_spec__0___boxed(lean_object* v_constName_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_){
_start:
{
lean_object* v_res_1576_; 
v_res_1576_ = l_Lean_getConstInfo___at___00Lean_Meta_inferProjType_spec__0(v_constName_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_);
lean_dec(v___y_1574_);
lean_dec_ref(v___y_1573_);
lean_dec(v___y_1572_);
lean_dec_ref(v___y_1571_);
return v_res_1576_;
}
}
static lean_object* _init_l_Lean_Meta_inferProjType___closed__0(void){
_start:
{
lean_object* v___x_1577_; lean_object* v_dummy_1578_; 
v___x_1577_ = lean_box(0);
v_dummy_1578_ = l_Lean_Expr_sort___override(v___x_1577_);
return v_dummy_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferProjType(lean_object* v_structName_1579_, lean_object* v_idx_1580_, lean_object* v_e_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v___x_1587_; 
lean_inc_ref(v_e_1581_);
v___x_1587_ = lean_infer_type(v_e_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
if (lean_obj_tag(v___x_1587_) == 0)
{
lean_object* v_a_1588_; lean_object* v___x_1589_; 
v_a_1588_ = lean_ctor_get(v___x_1587_, 0);
lean_inc(v_a_1588_);
lean_dec_ref_known(v___x_1587_, 1);
v___x_1589_ = lean_whnf(v_a_1588_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
if (lean_obj_tag(v___x_1589_) == 0)
{
lean_object* v_a_1590_; lean_object* v___x_1591_; 
v_a_1590_ = lean_ctor_get(v___x_1589_, 0);
lean_inc(v_a_1590_);
lean_dec_ref_known(v___x_1589_, 1);
v___x_1591_ = l_Lean_Expr_getAppFn(v_a_1590_);
if (lean_obj_tag(v___x_1591_) == 4)
{
lean_object* v_declName_1592_; lean_object* v_us_1593_; lean_object* v___x_1594_; lean_object* v_env_1598_; uint8_t v___x_1599_; lean_object* v___x_1600_; 
v_declName_1592_ = lean_ctor_get(v___x_1591_, 0);
lean_inc(v_declName_1592_);
v_us_1593_ = lean_ctor_get(v___x_1591_, 1);
lean_inc(v_us_1593_);
lean_dec_ref_known(v___x_1591_, 2);
v___x_1594_ = lean_st_ref_get(v_a_1585_);
v_env_1598_ = lean_ctor_get(v___x_1594_, 0);
lean_inc_ref(v_env_1598_);
lean_dec(v___x_1594_);
v___x_1599_ = 0;
v___x_1600_ = l_Lean_Environment_find_x3f(v_env_1598_, v_declName_1592_, v___x_1599_);
if (lean_obj_tag(v___x_1600_) == 0)
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
lean_dec(v_us_1593_);
v___x_1601_ = lean_box(0);
v___x_1602_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1579_, v_idx_1580_, v_e_1581_, v_a_1590_, lean_box(0), v___x_1601_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
return v___x_1602_;
}
else
{
lean_object* v_val_1603_; 
v_val_1603_ = lean_ctor_get(v___x_1600_, 0);
lean_inc(v_val_1603_);
lean_dec_ref_known(v___x_1600_, 1);
if (lean_obj_tag(v_val_1603_) == 5)
{
lean_object* v_val_1604_; lean_object* v_ctors_1605_; 
v_val_1604_ = lean_ctor_get(v_val_1603_, 0);
lean_inc_ref(v_val_1604_);
lean_dec_ref_known(v_val_1603_, 1);
v_ctors_1605_ = lean_ctor_get(v_val_1604_, 4);
lean_inc(v_ctors_1605_);
if (lean_obj_tag(v_ctors_1605_) == 1)
{
lean_object* v_tail_1606_; 
v_tail_1606_ = lean_ctor_get(v_ctors_1605_, 1);
if (lean_obj_tag(v_tail_1606_) == 0)
{
lean_object* v_toConstantVal_1607_; lean_object* v_numParams_1608_; uint8_t v_hasProjections_1609_; lean_object* v_head_1610_; lean_object* v___x_1611_; 
v_toConstantVal_1607_ = lean_ctor_get(v_val_1604_, 0);
lean_inc_ref(v_toConstantVal_1607_);
v_numParams_1608_ = lean_ctor_get(v_val_1604_, 1);
lean_inc(v_numParams_1608_);
v_hasProjections_1609_ = lean_ctor_get_uint8(v_val_1604_, sizeof(void*)*6 + 4);
lean_dec_ref(v_val_1604_);
v_head_1610_ = lean_ctor_get(v_ctors_1605_, 0);
lean_inc(v_head_1610_);
lean_dec_ref_known(v_ctors_1605_, 2);
v___x_1611_ = l_Lean_getConstInfo___at___00Lean_Meta_inferProjType_spec__0(v_head_1610_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
if (lean_obj_tag(v___x_1611_) == 0)
{
lean_object* v_a_1612_; 
v_a_1612_ = lean_ctor_get(v___x_1611_, 0);
lean_inc(v_a_1612_);
lean_dec_ref_known(v___x_1611_, 1);
if (lean_obj_tag(v_a_1612_) == 6)
{
lean_object* v_val_1613_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1649_; lean_object* v___y_1650_; lean_object* v___y_1651_; lean_object* v___y_1652_; lean_object* v_name_1663_; uint8_t v___x_1664_; 
v_val_1613_ = lean_ctor_get(v_a_1612_, 0);
lean_inc_ref(v_val_1613_);
lean_dec_ref_known(v_a_1612_, 1);
v_name_1663_ = lean_ctor_get(v_toConstantVal_1607_, 0);
lean_inc(v_name_1663_);
lean_dec_ref(v_toConstantVal_1607_);
v___x_1664_ = lean_name_eq(v_name_1663_, v_structName_1579_);
lean_dec(v_name_1663_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v_a_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1674_; 
lean_dec_ref(v_val_1613_);
lean_dec(v_numParams_1608_);
lean_dec(v_us_1593_);
v___x_1665_ = lean_box(0);
v___x_1666_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1579_, v_idx_1580_, v_e_1581_, v_a_1590_, lean_box(0), v___x_1665_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
v_a_1667_ = lean_ctor_get(v___x_1666_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1669_ = v___x_1666_;
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_a_1667_);
lean_dec(v___x_1666_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1674_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1672_; 
if (v_isShared_1670_ == 0)
{
v___x_1672_ = v___x_1669_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_a_1667_);
v___x_1672_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
return v___x_1672_;
}
}
}
else
{
v___y_1649_ = v_a_1582_;
v___y_1650_ = v_a_1583_;
v___y_1651_ = v_a_1584_;
v___y_1652_ = v_a_1585_;
goto v___jp_1648_;
}
v___jp_1614_:
{
lean_object* v_toConstantVal_1619_; lean_object* v_name_1620_; lean_object* v_nargs_1621_; lean_object* v_dummy_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v_toConstantVal_1619_ = lean_ctor_get(v_val_1613_, 0);
lean_inc_ref(v_toConstantVal_1619_);
lean_dec_ref(v_val_1613_);
v_name_1620_ = lean_ctor_get(v_toConstantVal_1619_, 0);
lean_inc(v_name_1620_);
lean_dec_ref(v_toConstantVal_1619_);
v_nargs_1621_ = l_Lean_Expr_getAppNumArgs(v_a_1590_);
v_dummy_1622_ = lean_obj_once(&l_Lean_Meta_inferProjType___closed__0, &l_Lean_Meta_inferProjType___closed__0_once, _init_l_Lean_Meta_inferProjType___closed__0);
lean_inc(v_nargs_1621_);
v___x_1623_ = lean_mk_array(v_nargs_1621_, v_dummy_1622_);
v___x_1624_ = lean_unsigned_to_nat(1u);
v___x_1625_ = lean_nat_sub(v_nargs_1621_, v___x_1624_);
lean_dec(v_nargs_1621_);
lean_inc(v_a_1590_);
v___x_1626_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_1590_, v___x_1623_, v___x_1625_);
v___x_1627_ = l_Lean_mkConst(v_name_1620_, v_us_1593_);
v___x_1628_ = lean_unsigned_to_nat(0u);
v___x_1629_ = l_Array_toSubarray___redArg(v___x_1626_, v___x_1628_, v_numParams_1608_);
v___x_1630_ = l_Subarray_copy___redArg(v___x_1629_);
v___x_1631_ = l_Lean_Meta_inferAppType(v___x_1627_, v___x_1630_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
lean_dec_ref(v___x_1630_);
if (lean_obj_tag(v___x_1631_) == 0)
{
lean_object* v_a_1632_; lean_object* v___x_1633_; 
v_a_1632_ = lean_ctor_get(v___x_1631_, 0);
lean_inc(v_a_1632_);
lean_dec_ref_known(v___x_1631_, 1);
lean_inc(v_a_1590_);
lean_inc_ref(v_e_1581_);
lean_inc(v_structName_1579_);
lean_inc(v_idx_1580_);
v___x_1633_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___redArg(v_idx_1580_, v_structName_1579_, v_e_1581_, v_idx_1580_, v_a_1590_, v___x_1628_, v_a_1632_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_obj_tag(v___x_1633_) == 0)
{
lean_object* v_a_1634_; lean_object* v___x_1635_; 
v_a_1634_ = lean_ctor_get(v___x_1633_, 0);
lean_inc(v_a_1634_);
lean_dec_ref_known(v___x_1633_, 1);
v___x_1635_ = lean_whnf(v_a_1634_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
if (lean_obj_tag(v___x_1635_) == 0)
{
lean_object* v_a_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1647_; 
v_a_1636_ = lean_ctor_get(v___x_1635_, 0);
v_isSharedCheck_1647_ = !lean_is_exclusive(v___x_1635_);
if (v_isSharedCheck_1647_ == 0)
{
v___x_1638_ = v___x_1635_;
v_isShared_1639_ = v_isSharedCheck_1647_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_a_1636_);
lean_dec(v___x_1635_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1647_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
if (lean_obj_tag(v_a_1636_) == 7)
{
lean_object* v_binderType_1640_; lean_object* v___x_1641_; lean_object* v___x_1643_; 
lean_dec(v_a_1590_);
lean_dec_ref(v_e_1581_);
lean_dec(v_idx_1580_);
lean_dec(v_structName_1579_);
v_binderType_1640_ = lean_ctor_get(v_a_1636_, 1);
lean_inc_ref(v_binderType_1640_);
lean_dec_ref_known(v_a_1636_, 3);
v___x_1641_ = lean_expr_consume_type_annotations(v_binderType_1640_);
if (v_isShared_1639_ == 0)
{
lean_ctor_set(v___x_1638_, 0, v___x_1641_);
v___x_1643_ = v___x_1638_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v___x_1641_);
v___x_1643_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
return v___x_1643_;
}
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; 
lean_del_object(v___x_1638_);
lean_dec(v_a_1636_);
v___x_1645_ = lean_box(0);
v___x_1646_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1579_, v_idx_1580_, v_e_1581_, v_a_1590_, lean_box(0), v___x_1645_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
return v___x_1646_;
}
}
}
else
{
lean_dec(v_a_1590_);
lean_dec_ref(v_e_1581_);
lean_dec(v_idx_1580_);
lean_dec(v_structName_1579_);
return v___x_1635_;
}
}
else
{
lean_dec(v_a_1590_);
lean_dec_ref(v_e_1581_);
lean_dec(v_idx_1580_);
lean_dec(v_structName_1579_);
return v___x_1633_;
}
}
else
{
lean_dec(v_a_1590_);
lean_dec_ref(v_e_1581_);
lean_dec(v_idx_1580_);
lean_dec(v_structName_1579_);
return v___x_1631_;
}
}
v___jp_1648_:
{
if (v_hasProjections_1609_ == 0)
{
lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v_a_1655_; lean_object* v___x_1657_; uint8_t v_isShared_1658_; uint8_t v_isSharedCheck_1662_; 
lean_dec_ref(v_val_1613_);
lean_dec(v_numParams_1608_);
lean_dec(v_us_1593_);
v___x_1653_ = lean_box(0);
v___x_1654_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1579_, v_idx_1580_, v_e_1581_, v_a_1590_, lean_box(0), v___x_1653_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
v_a_1655_ = lean_ctor_get(v___x_1654_, 0);
v_isSharedCheck_1662_ = !lean_is_exclusive(v___x_1654_);
if (v_isSharedCheck_1662_ == 0)
{
v___x_1657_ = v___x_1654_;
v_isShared_1658_ = v_isSharedCheck_1662_;
goto v_resetjp_1656_;
}
else
{
lean_inc(v_a_1655_);
lean_dec(v___x_1654_);
v___x_1657_ = lean_box(0);
v_isShared_1658_ = v_isSharedCheck_1662_;
goto v_resetjp_1656_;
}
v_resetjp_1656_:
{
lean_object* v___x_1660_; 
if (v_isShared_1658_ == 0)
{
v___x_1660_ = v___x_1657_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v_a_1655_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
}
}
}
else
{
v___y_1615_ = v___y_1649_;
v___y_1616_ = v___y_1650_;
v___y_1617_ = v___y_1651_;
v___y_1618_ = v___y_1652_;
goto v___jp_1614_;
}
}
}
else
{
lean_object* v___x_1675_; lean_object* v___x_1676_; 
lean_dec(v_a_1612_);
lean_dec(v_numParams_1608_);
lean_dec_ref(v_toConstantVal_1607_);
lean_dec(v_us_1593_);
v___x_1675_ = lean_box(0);
v___x_1676_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1579_, v_idx_1580_, v_e_1581_, v_a_1590_, lean_box(0), v___x_1675_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
return v___x_1676_;
}
}
else
{
lean_object* v_a_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1684_; 
lean_dec(v_numParams_1608_);
lean_dec_ref(v_toConstantVal_1607_);
lean_dec(v_us_1593_);
lean_dec(v_a_1590_);
lean_dec_ref(v_e_1581_);
lean_dec(v_idx_1580_);
lean_dec(v_structName_1579_);
v_a_1677_ = lean_ctor_get(v___x_1611_, 0);
v_isSharedCheck_1684_ = !lean_is_exclusive(v___x_1611_);
if (v_isSharedCheck_1684_ == 0)
{
v___x_1679_ = v___x_1611_;
v_isShared_1680_ = v_isSharedCheck_1684_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_a_1677_);
lean_dec(v___x_1611_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1684_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v___x_1682_; 
if (v_isShared_1680_ == 0)
{
v___x_1682_ = v___x_1679_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1683_; 
v_reuseFailAlloc_1683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1683_, 0, v_a_1677_);
v___x_1682_ = v_reuseFailAlloc_1683_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
return v___x_1682_;
}
}
}
}
else
{
lean_dec_ref_known(v_ctors_1605_, 2);
lean_dec_ref(v_val_1604_);
lean_dec(v_us_1593_);
goto v___jp_1595_;
}
}
else
{
lean_dec(v_ctors_1605_);
lean_dec_ref(v_val_1604_);
lean_dec(v_us_1593_);
goto v___jp_1595_;
}
}
else
{
lean_object* v___x_1685_; lean_object* v___x_1686_; 
lean_dec(v_val_1603_);
lean_dec(v_us_1593_);
v___x_1685_ = lean_box(0);
v___x_1686_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1579_, v_idx_1580_, v_e_1581_, v_a_1590_, lean_box(0), v___x_1685_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
return v___x_1686_;
}
}
v___jp_1595_:
{
lean_object* v___x_1596_; lean_object* v___x_1597_; 
v___x_1596_ = lean_box(0);
v___x_1597_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1579_, v_idx_1580_, v_e_1581_, v_a_1590_, lean_box(0), v___x_1596_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
return v___x_1597_;
}
}
else
{
lean_object* v___x_1687_; lean_object* v___x_1688_; 
lean_dec_ref(v___x_1591_);
v___x_1687_ = lean_box(0);
v___x_1688_ = l_Lean_Meta_inferProjType___lam__0(v_structName_1579_, v_idx_1580_, v_e_1581_, v_a_1590_, lean_box(0), v___x_1687_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_);
return v___x_1688_;
}
}
else
{
lean_dec_ref(v_e_1581_);
lean_dec(v_idx_1580_);
lean_dec(v_structName_1579_);
return v___x_1589_;
}
}
else
{
lean_dec_ref(v_e_1581_);
lean_dec(v_idx_1580_);
lean_dec(v_structName_1579_);
return v___x_1587_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferProjType___boxed(lean_object* v_structName_1689_, lean_object* v_idx_1690_, lean_object* v_e_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_){
_start:
{
lean_object* v_res_1697_; 
v_res_1697_ = l_Lean_Meta_inferProjType(v_structName_1689_, v_idx_1690_, v_e_1691_, v_a_1692_, v_a_1693_, v_a_1694_, v_a_1695_);
lean_dec(v_a_1695_);
lean_dec_ref(v_a_1694_);
lean_dec(v_a_1693_);
lean_dec_ref(v_a_1692_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1(lean_object* v_upperBound_1698_, lean_object* v_structName_1699_, lean_object* v_e_1700_, lean_object* v_idx_1701_, lean_object* v_a_1702_, lean_object* v_inst_1703_, lean_object* v_R_1704_, lean_object* v_a_1705_, lean_object* v_b_1706_, lean_object* v_c_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___redArg(v_upperBound_1698_, v_structName_1699_, v_e_1700_, v_idx_1701_, v_a_1702_, v_a_1705_, v_b_1706_, v___y_1708_, v___y_1709_, v___y_1710_, v___y_1711_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1___boxed(lean_object* v_upperBound_1714_, lean_object* v_structName_1715_, lean_object* v_e_1716_, lean_object* v_idx_1717_, lean_object* v_a_1718_, lean_object* v_inst_1719_, lean_object* v_R_1720_, lean_object* v_a_1721_, lean_object* v_b_1722_, lean_object* v_c_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
lean_object* v_res_1729_; 
v_res_1729_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1(v_upperBound_1714_, v_structName_1715_, v_e_1716_, v_idx_1717_, v_a_1718_, v_inst_1719_, v_R_1720_, v_a_1721_, v_b_1722_, v_c_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_);
lean_dec(v___y_1727_);
lean_dec_ref(v___y_1726_);
lean_dec(v___y_1725_);
lean_dec_ref(v___y_1724_);
lean_dec(v_upperBound_1714_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1(lean_object* v_upperBound_1730_, lean_object* v_structName_1731_, lean_object* v_e_1732_, lean_object* v_idx_1733_, lean_object* v_a_1734_, lean_object* v_inst_1735_, lean_object* v_R_1736_, lean_object* v_a_1737_, lean_object* v_b_1738_, lean_object* v_c_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_){
_start:
{
lean_object* v___x_1745_; 
v___x_1745_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___redArg(v_upperBound_1730_, v_structName_1731_, v_e_1732_, v_idx_1733_, v_a_1734_, v_a_1737_, v_b_1738_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1___boxed(lean_object* v_upperBound_1746_, lean_object* v_structName_1747_, lean_object* v_e_1748_, lean_object* v_idx_1749_, lean_object* v_a_1750_, lean_object* v_inst_1751_, lean_object* v_R_1752_, lean_object* v_a_1753_, lean_object* v_b_1754_, lean_object* v_c_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_){
_start:
{
lean_object* v_res_1761_; 
v_res_1761_ = l_WellFounded_opaqueFix_u2083___at___00WellFounded_opaqueFix_u2083___at___00Lean_Meta_inferProjType_spec__1_spec__1(v_upperBound_1746_, v_structName_1747_, v_e_1748_, v_idx_1749_, v_a_1750_, v_inst_1751_, v_R_1752_, v_a_1753_, v_b_1754_, v_c_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
lean_dec(v___y_1757_);
lean_dec_ref(v___y_1756_);
lean_dec(v_upperBound_1746_);
return v_res_1761_;
}
}
static lean_object* _init_l_Lean_Meta_throwTypeExpected___redArg___closed__1(void){
_start:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; 
v___x_1763_ = ((lean_object*)(l_Lean_Meta_throwTypeExpected___redArg___closed__0));
v___x_1764_ = l_Lean_stringToMessageData(v___x_1763_);
return v___x_1764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwTypeExpected___redArg(lean_object* v_type_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_){
_start:
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1771_ = lean_obj_once(&l_Lean_Meta_throwTypeExpected___redArg___closed__1, &l_Lean_Meta_throwTypeExpected___redArg___closed__1_once, _init_l_Lean_Meta_throwTypeExpected___redArg___closed__1);
v___x_1772_ = l_Lean_indentExpr(v_type_1765_);
v___x_1773_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1771_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
v___x_1774_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_1773_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_);
return v___x_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwTypeExpected___redArg___boxed(lean_object* v_type_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_){
_start:
{
lean_object* v_res_1781_; 
v_res_1781_ = l_Lean_Meta_throwTypeExpected___redArg(v_type_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_);
lean_dec(v_a_1779_);
lean_dec_ref(v_a_1778_);
lean_dec(v_a_1777_);
lean_dec_ref(v_a_1776_);
return v_res_1781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwTypeExpected(lean_object* v_00_u03b1_1782_, lean_object* v_type_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_){
_start:
{
lean_object* v___x_1789_; 
v___x_1789_ = l_Lean_Meta_throwTypeExpected___redArg(v_type_1783_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwTypeExpected___boxed(lean_object* v_00_u03b1_1790_, lean_object* v_type_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_){
_start:
{
lean_object* v_res_1797_; 
v_res_1797_ = l_Lean_Meta_throwTypeExpected(v_00_u03b1_1790_, v_type_1791_, v_a_1792_, v_a_1793_, v_a_1794_, v_a_1795_);
lean_dec(v_a_1795_);
lean_dec_ref(v_a_1794_);
lean_dec(v_a_1793_);
lean_dec_ref(v_a_1792_);
return v_res_1797_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_1798_, lean_object* v_x_1799_, lean_object* v_x_1800_, lean_object* v_x_1801_){
_start:
{
lean_object* v_ks_1802_; lean_object* v_vs_1803_; lean_object* v___x_1805_; uint8_t v_isShared_1806_; uint8_t v_isSharedCheck_1827_; 
v_ks_1802_ = lean_ctor_get(v_x_1798_, 0);
v_vs_1803_ = lean_ctor_get(v_x_1798_, 1);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_x_1798_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1805_ = v_x_1798_;
v_isShared_1806_ = v_isSharedCheck_1827_;
goto v_resetjp_1804_;
}
else
{
lean_inc(v_vs_1803_);
lean_inc(v_ks_1802_);
lean_dec(v_x_1798_);
v___x_1805_ = lean_box(0);
v_isShared_1806_ = v_isSharedCheck_1827_;
goto v_resetjp_1804_;
}
v_resetjp_1804_:
{
lean_object* v___x_1807_; uint8_t v___x_1808_; 
v___x_1807_ = lean_array_get_size(v_ks_1802_);
v___x_1808_ = lean_nat_dec_lt(v_x_1799_, v___x_1807_);
if (v___x_1808_ == 0)
{
lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1812_; 
lean_dec(v_x_1799_);
v___x_1809_ = lean_array_push(v_ks_1802_, v_x_1800_);
v___x_1810_ = lean_array_push(v_vs_1803_, v_x_1801_);
if (v_isShared_1806_ == 0)
{
lean_ctor_set(v___x_1805_, 1, v___x_1810_);
lean_ctor_set(v___x_1805_, 0, v___x_1809_);
v___x_1812_ = v___x_1805_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___x_1809_);
lean_ctor_set(v_reuseFailAlloc_1813_, 1, v___x_1810_);
v___x_1812_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
return v___x_1812_;
}
}
else
{
lean_object* v_k_x27_1814_; uint8_t v___x_1815_; 
v_k_x27_1814_ = lean_array_fget_borrowed(v_ks_1802_, v_x_1799_);
v___x_1815_ = l_Lean_instBEqMVarId_beq(v_x_1800_, v_k_x27_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1817_; 
if (v_isShared_1806_ == 0)
{
v___x_1817_ = v___x_1805_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1821_; 
v_reuseFailAlloc_1821_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1821_, 0, v_ks_1802_);
lean_ctor_set(v_reuseFailAlloc_1821_, 1, v_vs_1803_);
v___x_1817_ = v_reuseFailAlloc_1821_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1818_ = lean_unsigned_to_nat(1u);
v___x_1819_ = lean_nat_add(v_x_1799_, v___x_1818_);
lean_dec(v_x_1799_);
v_x_1798_ = v___x_1817_;
v_x_1799_ = v___x_1819_;
goto _start;
}
}
else
{
lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1825_; 
v___x_1822_ = lean_array_fset(v_ks_1802_, v_x_1799_, v_x_1800_);
v___x_1823_ = lean_array_fset(v_vs_1803_, v_x_1799_, v_x_1801_);
lean_dec(v_x_1799_);
if (v_isShared_1806_ == 0)
{
lean_ctor_set(v___x_1805_, 1, v___x_1823_);
lean_ctor_set(v___x_1805_, 0, v___x_1822_);
v___x_1825_ = v___x_1805_;
goto v_reusejp_1824_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v___x_1822_);
lean_ctor_set(v_reuseFailAlloc_1826_, 1, v___x_1823_);
v___x_1825_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1824_;
}
v_reusejp_1824_:
{
return v___x_1825_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_n_1828_, lean_object* v_k_1829_, lean_object* v_v_1830_){
_start:
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = lean_unsigned_to_nat(0u);
v___x_1832_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_n_1828_, v___x_1831_, v_k_1829_, v_v_1830_);
return v___x_1832_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1833_; 
v___x_1833_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg(lean_object* v_x_1834_, size_t v_x_1835_, size_t v_x_1836_, lean_object* v_x_1837_, lean_object* v_x_1838_){
_start:
{
if (lean_obj_tag(v_x_1834_) == 0)
{
lean_object* v_es_1839_; size_t v___x_1840_; size_t v___x_1841_; lean_object* v_j_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; 
v_es_1839_ = lean_ctor_get(v_x_1834_, 0);
v___x_1840_ = ((size_t)31ULL);
v___x_1841_ = lean_usize_land(v_x_1835_, v___x_1840_);
v_j_1842_ = lean_usize_to_nat(v___x_1841_);
v___x_1843_ = lean_array_get_size(v_es_1839_);
v___x_1844_ = lean_nat_dec_lt(v_j_1842_, v___x_1843_);
if (v___x_1844_ == 0)
{
lean_dec(v_j_1842_);
lean_dec(v_x_1838_);
lean_dec(v_x_1837_);
return v_x_1834_;
}
else
{
lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_1883_; 
lean_inc_ref(v_es_1839_);
v_isSharedCheck_1883_ = !lean_is_exclusive(v_x_1834_);
if (v_isSharedCheck_1883_ == 0)
{
lean_object* v_unused_1884_; 
v_unused_1884_ = lean_ctor_get(v_x_1834_, 0);
lean_dec(v_unused_1884_);
v___x_1846_ = v_x_1834_;
v_isShared_1847_ = v_isSharedCheck_1883_;
goto v_resetjp_1845_;
}
else
{
lean_dec(v_x_1834_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_1883_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v_v_1848_; lean_object* v___x_1849_; lean_object* v_xs_x27_1850_; lean_object* v___y_1852_; 
v_v_1848_ = lean_array_fget(v_es_1839_, v_j_1842_);
v___x_1849_ = lean_box(0);
v_xs_x27_1850_ = lean_array_fset(v_es_1839_, v_j_1842_, v___x_1849_);
switch(lean_obj_tag(v_v_1848_))
{
case 0:
{
lean_object* v_key_1857_; lean_object* v_val_1858_; lean_object* v___x_1860_; uint8_t v_isShared_1861_; uint8_t v_isSharedCheck_1868_; 
v_key_1857_ = lean_ctor_get(v_v_1848_, 0);
v_val_1858_ = lean_ctor_get(v_v_1848_, 1);
v_isSharedCheck_1868_ = !lean_is_exclusive(v_v_1848_);
if (v_isSharedCheck_1868_ == 0)
{
v___x_1860_ = v_v_1848_;
v_isShared_1861_ = v_isSharedCheck_1868_;
goto v_resetjp_1859_;
}
else
{
lean_inc(v_val_1858_);
lean_inc(v_key_1857_);
lean_dec(v_v_1848_);
v___x_1860_ = lean_box(0);
v_isShared_1861_ = v_isSharedCheck_1868_;
goto v_resetjp_1859_;
}
v_resetjp_1859_:
{
uint8_t v___x_1862_; 
v___x_1862_ = l_Lean_instBEqMVarId_beq(v_x_1837_, v_key_1857_);
if (v___x_1862_ == 0)
{
lean_object* v___x_1863_; lean_object* v___x_1864_; 
lean_del_object(v___x_1860_);
v___x_1863_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1857_, v_val_1858_, v_x_1837_, v_x_1838_);
v___x_1864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1863_);
v___y_1852_ = v___x_1864_;
goto v___jp_1851_;
}
else
{
lean_object* v___x_1866_; 
lean_dec(v_val_1858_);
lean_dec(v_key_1857_);
if (v_isShared_1861_ == 0)
{
lean_ctor_set(v___x_1860_, 1, v_x_1838_);
lean_ctor_set(v___x_1860_, 0, v_x_1837_);
v___x_1866_ = v___x_1860_;
goto v_reusejp_1865_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v_x_1837_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v_x_1838_);
v___x_1866_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1865_;
}
v_reusejp_1865_:
{
v___y_1852_ = v___x_1866_;
goto v___jp_1851_;
}
}
}
}
case 1:
{
lean_object* v_node_1869_; lean_object* v___x_1871_; uint8_t v_isShared_1872_; uint8_t v_isSharedCheck_1881_; 
v_node_1869_ = lean_ctor_get(v_v_1848_, 0);
v_isSharedCheck_1881_ = !lean_is_exclusive(v_v_1848_);
if (v_isSharedCheck_1881_ == 0)
{
v___x_1871_ = v_v_1848_;
v_isShared_1872_ = v_isSharedCheck_1881_;
goto v_resetjp_1870_;
}
else
{
lean_inc(v_node_1869_);
lean_dec(v_v_1848_);
v___x_1871_ = lean_box(0);
v_isShared_1872_ = v_isSharedCheck_1881_;
goto v_resetjp_1870_;
}
v_resetjp_1870_:
{
size_t v___x_1873_; size_t v___x_1874_; size_t v___x_1875_; size_t v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1879_; 
v___x_1873_ = ((size_t)5ULL);
v___x_1874_ = lean_usize_shift_right(v_x_1835_, v___x_1873_);
v___x_1875_ = ((size_t)1ULL);
v___x_1876_ = lean_usize_add(v_x_1836_, v___x_1875_);
v___x_1877_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg(v_node_1869_, v___x_1874_, v___x_1876_, v_x_1837_, v_x_1838_);
if (v_isShared_1872_ == 0)
{
lean_ctor_set(v___x_1871_, 0, v___x_1877_);
v___x_1879_ = v___x_1871_;
goto v_reusejp_1878_;
}
else
{
lean_object* v_reuseFailAlloc_1880_; 
v_reuseFailAlloc_1880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1880_, 0, v___x_1877_);
v___x_1879_ = v_reuseFailAlloc_1880_;
goto v_reusejp_1878_;
}
v_reusejp_1878_:
{
v___y_1852_ = v___x_1879_;
goto v___jp_1851_;
}
}
}
default: 
{
lean_object* v___x_1882_; 
v___x_1882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1882_, 0, v_x_1837_);
lean_ctor_set(v___x_1882_, 1, v_x_1838_);
v___y_1852_ = v___x_1882_;
goto v___jp_1851_;
}
}
v___jp_1851_:
{
lean_object* v___x_1853_; lean_object* v___x_1855_; 
v___x_1853_ = lean_array_fset(v_xs_x27_1850_, v_j_1842_, v___y_1852_);
lean_dec(v_j_1842_);
if (v_isShared_1847_ == 0)
{
lean_ctor_set(v___x_1846_, 0, v___x_1853_);
v___x_1855_ = v___x_1846_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v___x_1853_);
v___x_1855_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
return v___x_1855_;
}
}
}
}
}
else
{
lean_object* v_ks_1885_; lean_object* v_vs_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1904_; 
v_ks_1885_ = lean_ctor_get(v_x_1834_, 0);
v_vs_1886_ = lean_ctor_get(v_x_1834_, 1);
v_isSharedCheck_1904_ = !lean_is_exclusive(v_x_1834_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1888_ = v_x_1834_;
v_isShared_1889_ = v_isSharedCheck_1904_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_vs_1886_);
lean_inc(v_ks_1885_);
lean_dec(v_x_1834_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1904_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1891_; 
if (v_isShared_1889_ == 0)
{
v___x_1891_ = v___x_1888_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v_ks_1885_);
lean_ctor_set(v_reuseFailAlloc_1903_, 1, v_vs_1886_);
v___x_1891_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
lean_object* v_newNode_1892_; size_t v___x_1893_; uint8_t v___x_1894_; 
v_newNode_1892_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1891_, v_x_1837_, v_x_1838_);
v___x_1893_ = ((size_t)7ULL);
v___x_1894_ = lean_usize_dec_le(v___x_1893_, v_x_1836_);
if (v___x_1894_ == 0)
{
lean_object* v___x_1895_; lean_object* v___x_1896_; uint8_t v___x_1897_; 
v___x_1895_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1892_);
v___x_1896_ = lean_unsigned_to_nat(4u);
v___x_1897_ = lean_nat_dec_lt(v___x_1895_, v___x_1896_);
lean_dec(v___x_1895_);
if (v___x_1897_ == 0)
{
lean_object* v_ks_1898_; lean_object* v_vs_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v_ks_1898_ = lean_ctor_get(v_newNode_1892_, 0);
lean_inc_ref(v_ks_1898_);
v_vs_1899_ = lean_ctor_get(v_newNode_1892_, 1);
lean_inc_ref(v_vs_1899_);
lean_dec_ref(v_newNode_1892_);
v___x_1900_ = lean_unsigned_to_nat(0u);
v___x_1901_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_1902_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___redArg(v_x_1836_, v_ks_1898_, v_vs_1899_, v___x_1900_, v___x_1901_);
lean_dec_ref(v_vs_1899_);
lean_dec_ref(v_ks_1898_);
return v___x_1902_;
}
else
{
return v_newNode_1892_;
}
}
else
{
return v_newNode_1892_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___redArg(size_t v_depth_1905_, lean_object* v_keys_1906_, lean_object* v_vals_1907_, lean_object* v_i_1908_, lean_object* v_entries_1909_){
_start:
{
lean_object* v___x_1910_; uint8_t v___x_1911_; 
v___x_1910_ = lean_array_get_size(v_keys_1906_);
v___x_1911_ = lean_nat_dec_lt(v_i_1908_, v___x_1910_);
if (v___x_1911_ == 0)
{
lean_dec(v_i_1908_);
return v_entries_1909_;
}
else
{
lean_object* v_k_1912_; lean_object* v_v_1913_; uint64_t v___x_1914_; size_t v_h_1915_; size_t v___x_1916_; lean_object* v___x_1917_; size_t v___x_1918_; size_t v___x_1919_; size_t v___x_1920_; size_t v_h_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; 
v_k_1912_ = lean_array_fget_borrowed(v_keys_1906_, v_i_1908_);
v_v_1913_ = lean_array_fget_borrowed(v_vals_1907_, v_i_1908_);
v___x_1914_ = l_Lean_instHashableMVarId_hash(v_k_1912_);
v_h_1915_ = lean_uint64_to_usize(v___x_1914_);
v___x_1916_ = ((size_t)5ULL);
v___x_1917_ = lean_unsigned_to_nat(1u);
v___x_1918_ = ((size_t)1ULL);
v___x_1919_ = lean_usize_sub(v_depth_1905_, v___x_1918_);
v___x_1920_ = lean_usize_mul(v___x_1916_, v___x_1919_);
v_h_1921_ = lean_usize_shift_right(v_h_1915_, v___x_1920_);
v___x_1922_ = lean_nat_add(v_i_1908_, v___x_1917_);
lean_dec(v_i_1908_);
lean_inc(v_v_1913_);
lean_inc(v_k_1912_);
v___x_1923_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg(v_entries_1909_, v_h_1921_, v_depth_1905_, v_k_1912_, v_v_1913_);
v_i_1908_ = v___x_1922_;
v_entries_1909_ = v___x_1923_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_depth_1925_, lean_object* v_keys_1926_, lean_object* v_vals_1927_, lean_object* v_i_1928_, lean_object* v_entries_1929_){
_start:
{
size_t v_depth_boxed_1930_; lean_object* v_res_1931_; 
v_depth_boxed_1930_ = lean_unbox_usize(v_depth_1925_);
lean_dec(v_depth_1925_);
v_res_1931_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_boxed_1930_, v_keys_1926_, v_vals_1927_, v_i_1928_, v_entries_1929_);
lean_dec_ref(v_vals_1927_);
lean_dec_ref(v_keys_1926_);
return v_res_1931_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_1932_, lean_object* v_x_1933_, lean_object* v_x_1934_, lean_object* v_x_1935_, lean_object* v_x_1936_){
_start:
{
size_t v_x_1151__boxed_1937_; size_t v_x_1152__boxed_1938_; lean_object* v_res_1939_; 
v_x_1151__boxed_1937_ = lean_unbox_usize(v_x_1933_);
lean_dec(v_x_1933_);
v_x_1152__boxed_1938_ = lean_unbox_usize(v_x_1934_);
lean_dec(v_x_1934_);
v_res_1939_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg(v_x_1932_, v_x_1151__boxed_1937_, v_x_1152__boxed_1938_, v_x_1935_, v_x_1936_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0___redArg(lean_object* v_x_1940_, lean_object* v_x_1941_, lean_object* v_x_1942_){
_start:
{
uint64_t v___x_1943_; size_t v___x_1944_; size_t v___x_1945_; lean_object* v___x_1946_; 
v___x_1943_ = l_Lean_instHashableMVarId_hash(v_x_1941_);
v___x_1944_ = lean_uint64_to_usize(v___x_1943_);
v___x_1945_ = ((size_t)1ULL);
v___x_1946_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg(v_x_1940_, v___x_1944_, v___x_1945_, v_x_1941_, v_x_1942_);
return v___x_1946_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___redArg(lean_object* v_mvarId_1947_, lean_object* v_val_1948_, lean_object* v___y_1949_){
_start:
{
lean_object* v___x_1951_; lean_object* v_mctx_1952_; lean_object* v_cache_1953_; lean_object* v_zetaDeltaFVarIds_1954_; lean_object* v_postponed_1955_; lean_object* v_diag_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1985_; 
v___x_1951_ = lean_st_ref_take(v___y_1949_);
v_mctx_1952_ = lean_ctor_get(v___x_1951_, 0);
v_cache_1953_ = lean_ctor_get(v___x_1951_, 1);
v_zetaDeltaFVarIds_1954_ = lean_ctor_get(v___x_1951_, 2);
v_postponed_1955_ = lean_ctor_get(v___x_1951_, 3);
v_diag_1956_ = lean_ctor_get(v___x_1951_, 4);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1951_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1958_ = v___x_1951_;
v_isShared_1959_ = v_isSharedCheck_1985_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_diag_1956_);
lean_inc(v_postponed_1955_);
lean_inc(v_zetaDeltaFVarIds_1954_);
lean_inc(v_cache_1953_);
lean_inc(v_mctx_1952_);
lean_dec(v___x_1951_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1985_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v_depth_1960_; lean_object* v_levelAssignDepth_1961_; lean_object* v_lmvarCounter_1962_; lean_object* v_mvarCounter_1963_; lean_object* v_lDecls_1964_; lean_object* v_decls_1965_; lean_object* v_userNames_1966_; lean_object* v_lAssignment_1967_; lean_object* v_eAssignment_1968_; lean_object* v_dAssignment_1969_; lean_object* v_instanceTypedMVars_1970_; lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1984_; 
v_depth_1960_ = lean_ctor_get(v_mctx_1952_, 0);
v_levelAssignDepth_1961_ = lean_ctor_get(v_mctx_1952_, 1);
v_lmvarCounter_1962_ = lean_ctor_get(v_mctx_1952_, 2);
v_mvarCounter_1963_ = lean_ctor_get(v_mctx_1952_, 3);
v_lDecls_1964_ = lean_ctor_get(v_mctx_1952_, 4);
v_decls_1965_ = lean_ctor_get(v_mctx_1952_, 5);
v_userNames_1966_ = lean_ctor_get(v_mctx_1952_, 6);
v_lAssignment_1967_ = lean_ctor_get(v_mctx_1952_, 7);
v_eAssignment_1968_ = lean_ctor_get(v_mctx_1952_, 8);
v_dAssignment_1969_ = lean_ctor_get(v_mctx_1952_, 9);
v_instanceTypedMVars_1970_ = lean_ctor_get(v_mctx_1952_, 10);
v_isSharedCheck_1984_ = !lean_is_exclusive(v_mctx_1952_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1972_ = v_mctx_1952_;
v_isShared_1973_ = v_isSharedCheck_1984_;
goto v_resetjp_1971_;
}
else
{
lean_inc(v_instanceTypedMVars_1970_);
lean_inc(v_dAssignment_1969_);
lean_inc(v_eAssignment_1968_);
lean_inc(v_lAssignment_1967_);
lean_inc(v_userNames_1966_);
lean_inc(v_decls_1965_);
lean_inc(v_lDecls_1964_);
lean_inc(v_mvarCounter_1963_);
lean_inc(v_lmvarCounter_1962_);
lean_inc(v_levelAssignDepth_1961_);
lean_inc(v_depth_1960_);
lean_dec(v_mctx_1952_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1984_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1977_; 
v___x_1974_ = lean_box(0);
v___x_1975_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0___redArg(v_eAssignment_1968_, v_mvarId_1947_, v_val_1948_);
if (v_isShared_1973_ == 0)
{
lean_ctor_set(v___x_1972_, 8, v___x_1975_);
v___x_1977_ = v___x_1972_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v_depth_1960_);
lean_ctor_set(v_reuseFailAlloc_1983_, 1, v_levelAssignDepth_1961_);
lean_ctor_set(v_reuseFailAlloc_1983_, 2, v_lmvarCounter_1962_);
lean_ctor_set(v_reuseFailAlloc_1983_, 3, v_mvarCounter_1963_);
lean_ctor_set(v_reuseFailAlloc_1983_, 4, v_lDecls_1964_);
lean_ctor_set(v_reuseFailAlloc_1983_, 5, v_decls_1965_);
lean_ctor_set(v_reuseFailAlloc_1983_, 6, v_userNames_1966_);
lean_ctor_set(v_reuseFailAlloc_1983_, 7, v_lAssignment_1967_);
lean_ctor_set(v_reuseFailAlloc_1983_, 8, v___x_1975_);
lean_ctor_set(v_reuseFailAlloc_1983_, 9, v_dAssignment_1969_);
lean_ctor_set(v_reuseFailAlloc_1983_, 10, v_instanceTypedMVars_1970_);
v___x_1977_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
lean_object* v___x_1979_; 
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 0, v___x_1977_);
v___x_1979_ = v___x_1958_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v___x_1977_);
lean_ctor_set(v_reuseFailAlloc_1982_, 1, v_cache_1953_);
lean_ctor_set(v_reuseFailAlloc_1982_, 2, v_zetaDeltaFVarIds_1954_);
lean_ctor_set(v_reuseFailAlloc_1982_, 3, v_postponed_1955_);
lean_ctor_set(v_reuseFailAlloc_1982_, 4, v_diag_1956_);
v___x_1979_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1980_ = lean_st_ref_put(v___y_1949_, v___x_1979_);
v___x_1981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1974_);
return v___x_1981_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___redArg___boxed(lean_object* v_mvarId_1986_, lean_object* v_val_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_){
_start:
{
lean_object* v_res_1990_; 
v_res_1990_ = l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___redArg(v_mvarId_1986_, v_val_1987_, v___y_1988_);
lean_dec(v___y_1988_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getLevel(lean_object* v_type_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_){
_start:
{
lean_object* v___x_1997_; 
lean_inc_ref(v_type_1991_);
v___x_1997_ = lean_infer_type(v_type_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_);
if (lean_obj_tag(v___x_1997_) == 0)
{
lean_object* v_a_1998_; lean_object* v___x_1999_; 
v_a_1998_ = lean_ctor_get(v___x_1997_, 0);
lean_inc(v_a_1998_);
lean_dec_ref_known(v___x_1997_, 1);
v___x_1999_ = l_Lean_Meta_whnfD(v_a_1998_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_);
if (lean_obj_tag(v___x_1999_) == 0)
{
lean_object* v_a_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2034_; 
v_a_2000_ = lean_ctor_get(v___x_1999_, 0);
v_isSharedCheck_2034_ = !lean_is_exclusive(v___x_1999_);
if (v_isSharedCheck_2034_ == 0)
{
v___x_2002_ = v___x_1999_;
v_isShared_2003_ = v_isSharedCheck_2034_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_a_2000_);
lean_dec(v___x_1999_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2034_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
switch(lean_obj_tag(v_a_2000_))
{
case 3:
{
lean_object* v_u_2004_; lean_object* v___x_2006_; 
lean_dec_ref(v_type_1991_);
v_u_2004_ = lean_ctor_get(v_a_2000_, 0);
lean_inc(v_u_2004_);
lean_dec_ref_known(v_a_2000_, 1);
if (v_isShared_2003_ == 0)
{
lean_ctor_set(v___x_2002_, 0, v_u_2004_);
v___x_2006_ = v___x_2002_;
goto v_reusejp_2005_;
}
else
{
lean_object* v_reuseFailAlloc_2007_; 
v_reuseFailAlloc_2007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2007_, 0, v_u_2004_);
v___x_2006_ = v_reuseFailAlloc_2007_;
goto v_reusejp_2005_;
}
v_reusejp_2005_:
{
return v___x_2006_;
}
}
case 2:
{
lean_object* v_mvarId_2008_; lean_object* v___x_2009_; 
lean_del_object(v___x_2002_);
v_mvarId_2008_ = lean_ctor_get(v_a_2000_, 0);
lean_inc_n(v_mvarId_2008_, 2);
lean_dec_ref_known(v_a_2000_, 1);
v___x_2009_ = l_Lean_MVarId_isReadOnlyOrSyntheticOpaque(v_mvarId_2008_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_);
if (lean_obj_tag(v___x_2009_) == 0)
{
lean_object* v_a_2010_; uint8_t v___x_2011_; 
v_a_2010_ = lean_ctor_get(v___x_2009_, 0);
lean_inc(v_a_2010_);
lean_dec_ref_known(v___x_2009_, 1);
v___x_2011_ = lean_unbox(v_a_2010_);
lean_dec(v_a_2010_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2012_; 
lean_dec_ref(v_type_1991_);
v___x_2012_ = l_Lean_Meta_mkFreshLevelMVar(v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_);
if (lean_obj_tag(v___x_2012_) == 0)
{
lean_object* v_a_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2022_; 
v_a_2013_ = lean_ctor_get(v___x_2012_, 0);
lean_inc_n(v_a_2013_, 2);
lean_dec_ref_known(v___x_2012_, 1);
v___x_2014_ = l_Lean_mkSort(v_a_2013_);
v___x_2015_ = l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___redArg(v_mvarId_2008_, v___x_2014_, v_a_1993_);
v_isSharedCheck_2022_ = !lean_is_exclusive(v___x_2015_);
if (v_isSharedCheck_2022_ == 0)
{
lean_object* v_unused_2023_; 
v_unused_2023_ = lean_ctor_get(v___x_2015_, 0);
lean_dec(v_unused_2023_);
v___x_2017_ = v___x_2015_;
v_isShared_2018_ = v_isSharedCheck_2022_;
goto v_resetjp_2016_;
}
else
{
lean_dec(v___x_2015_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2022_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2020_; 
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 0, v_a_2013_);
v___x_2020_ = v___x_2017_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2021_; 
v_reuseFailAlloc_2021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2021_, 0, v_a_2013_);
v___x_2020_ = v_reuseFailAlloc_2021_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
return v___x_2020_;
}
}
}
else
{
lean_dec(v_mvarId_2008_);
return v___x_2012_;
}
}
else
{
lean_object* v___x_2024_; 
lean_dec(v_mvarId_2008_);
v___x_2024_ = l_Lean_Meta_throwTypeExpected___redArg(v_type_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_);
return v___x_2024_;
}
}
else
{
lean_object* v_a_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2032_; 
lean_dec(v_mvarId_2008_);
lean_dec_ref(v_type_1991_);
v_a_2025_ = lean_ctor_get(v___x_2009_, 0);
v_isSharedCheck_2032_ = !lean_is_exclusive(v___x_2009_);
if (v_isSharedCheck_2032_ == 0)
{
v___x_2027_ = v___x_2009_;
v_isShared_2028_ = v_isSharedCheck_2032_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_a_2025_);
lean_dec(v___x_2009_);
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
v_reuseFailAlloc_2031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_a_2025_);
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
default: 
{
lean_object* v___x_2033_; 
lean_del_object(v___x_2002_);
lean_dec(v_a_2000_);
v___x_2033_ = l_Lean_Meta_throwTypeExpected___redArg(v_type_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_);
return v___x_2033_;
}
}
}
}
else
{
lean_object* v_a_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2042_; 
lean_dec_ref(v_type_1991_);
v_a_2035_ = lean_ctor_get(v___x_1999_, 0);
v_isSharedCheck_2042_ = !lean_is_exclusive(v___x_1999_);
if (v_isSharedCheck_2042_ == 0)
{
v___x_2037_ = v___x_1999_;
v_isShared_2038_ = v_isSharedCheck_2042_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_a_2035_);
lean_dec(v___x_1999_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2042_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
lean_object* v___x_2040_; 
if (v_isShared_2038_ == 0)
{
v___x_2040_ = v___x_2037_;
goto v_reusejp_2039_;
}
else
{
lean_object* v_reuseFailAlloc_2041_; 
v_reuseFailAlloc_2041_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2041_, 0, v_a_2035_);
v___x_2040_ = v_reuseFailAlloc_2041_;
goto v_reusejp_2039_;
}
v_reusejp_2039_:
{
return v___x_2040_;
}
}
}
}
else
{
lean_object* v_a_2043_; lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2050_; 
lean_dec_ref(v_type_1991_);
v_a_2043_ = lean_ctor_get(v___x_1997_, 0);
v_isSharedCheck_2050_ = !lean_is_exclusive(v___x_1997_);
if (v_isSharedCheck_2050_ == 0)
{
v___x_2045_ = v___x_1997_;
v_isShared_2046_ = v_isSharedCheck_2050_;
goto v_resetjp_2044_;
}
else
{
lean_inc(v_a_2043_);
lean_dec(v___x_1997_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2050_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
lean_object* v___x_2048_; 
if (v_isShared_2046_ == 0)
{
v___x_2048_ = v___x_2045_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v_a_2043_);
v___x_2048_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
return v___x_2048_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getLevel___boxed(lean_object* v_type_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_){
_start:
{
lean_object* v_res_2057_; 
v_res_2057_ = l_Lean_Meta_getLevel(v_type_2051_, v_a_2052_, v_a_2053_, v_a_2054_, v_a_2055_);
lean_dec(v_a_2055_);
lean_dec_ref(v_a_2054_);
lean_dec(v_a_2053_);
lean_dec_ref(v_a_2052_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0(lean_object* v_mvarId_2058_, lean_object* v_val_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_){
_start:
{
lean_object* v___x_2065_; 
v___x_2065_ = l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___redArg(v_mvarId_2058_, v_val_2059_, v___y_2061_);
return v___x_2065_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0___boxed(lean_object* v_mvarId_2066_, lean_object* v_val_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_){
_start:
{
lean_object* v_res_2073_; 
v_res_2073_ = l_Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0(v_mvarId_2066_, v_val_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
return v_res_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0(lean_object* v_00_u03b2_2074_, lean_object* v_x_2075_, lean_object* v_x_2076_, lean_object* v_x_2077_){
_start:
{
lean_object* v___x_2078_; 
v___x_2078_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0___redArg(v_x_2075_, v_x_2076_, v_x_2077_);
return v___x_2078_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2079_, lean_object* v_x_2080_, size_t v_x_2081_, size_t v_x_2082_, lean_object* v_x_2083_, lean_object* v_x_2084_){
_start:
{
lean_object* v___x_2085_; 
v___x_2085_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg(v_x_2080_, v_x_2081_, v_x_2082_, v_x_2083_, v_x_2084_);
return v___x_2085_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2086_, lean_object* v_x_2087_, lean_object* v_x_2088_, lean_object* v_x_2089_, lean_object* v_x_2090_, lean_object* v_x_2091_){
_start:
{
size_t v_x_1500__boxed_2092_; size_t v_x_1501__boxed_2093_; lean_object* v_res_2094_; 
v_x_1500__boxed_2092_ = lean_unbox_usize(v_x_2088_);
lean_dec(v_x_2088_);
v_x_1501__boxed_2093_ = lean_unbox_usize(v_x_2089_);
lean_dec(v_x_2089_);
v_res_2094_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1(v_00_u03b2_2086_, v_x_2087_, v_x_1500__boxed_2092_, v_x_1501__boxed_2093_, v_x_2090_, v_x_2091_);
return v_res_2094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2095_, lean_object* v_n_2096_, lean_object* v_k_2097_, lean_object* v_v_2098_){
_start:
{
lean_object* v___x_2099_; 
v___x_2099_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2___redArg(v_n_2096_, v_k_2097_, v_v_2098_);
return v___x_2099_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2100_, size_t v_depth_2101_, lean_object* v_keys_2102_, lean_object* v_vals_2103_, lean_object* v_heq_2104_, lean_object* v_i_2105_, lean_object* v_entries_2106_){
_start:
{
lean_object* v___x_2107_; 
v___x_2107_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_2101_, v_keys_2102_, v_vals_2103_, v_i_2105_, v_entries_2106_);
return v___x_2107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2108_, lean_object* v_depth_2109_, lean_object* v_keys_2110_, lean_object* v_vals_2111_, lean_object* v_heq_2112_, lean_object* v_i_2113_, lean_object* v_entries_2114_){
_start:
{
size_t v_depth_boxed_2115_; lean_object* v_res_2116_; 
v_depth_boxed_2115_ = lean_unbox_usize(v_depth_2109_);
lean_dec(v_depth_2109_);
v_res_2116_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_2108_, v_depth_boxed_2115_, v_keys_2110_, v_vals_2111_, v_heq_2112_, v_i_2113_, v_entries_2114_);
lean_dec_ref(v_vals_2111_);
lean_dec_ref(v_keys_2110_);
return v_res_2116_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2117_, lean_object* v_x_2118_, lean_object* v_x_2119_, lean_object* v_x_2120_, lean_object* v_x_2121_){
_start:
{
lean_object* v___x_2122_; 
v___x_2122_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_x_2118_, v_x_2119_, v_x_2120_, v_x_2121_);
return v___x_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___lam__0(lean_object* v_k_2123_, lean_object* v_b_2124_, lean_object* v_c_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_){
_start:
{
lean_object* v___x_2131_; 
lean_inc(v___y_2129_);
lean_inc_ref(v___y_2128_);
lean_inc(v___y_2127_);
lean_inc_ref(v___y_2126_);
v___x_2131_ = lean_apply_7(v_k_2123_, v_b_2124_, v_c_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, lean_box(0));
return v___x_2131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___lam__0___boxed(lean_object* v_k_2132_, lean_object* v_b_2133_, lean_object* v_c_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_){
_start:
{
lean_object* v_res_2140_; 
v_res_2140_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___lam__0(v_k_2132_, v_b_2133_, v_c_2134_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_2138_);
lean_dec(v___y_2138_);
lean_dec_ref(v___y_2137_);
lean_dec(v___y_2136_);
lean_dec_ref(v___y_2135_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg(lean_object* v_type_2141_, lean_object* v_k_2142_, uint8_t v_cleanupAnnotations_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
lean_object* v___f_2149_; uint8_t v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; 
v___f_2149_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2149_, 0, v_k_2142_);
v___x_2150_ = 0;
v___x_2151_ = lean_box(0);
v___x_2152_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_2150_, v___x_2151_, v_type_2141_, v___f_2149_, v_cleanupAnnotations_2143_, v___x_2150_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
if (lean_obj_tag(v___x_2152_) == 0)
{
lean_object* v_a_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2160_; 
v_a_2153_ = lean_ctor_get(v___x_2152_, 0);
v_isSharedCheck_2160_ = !lean_is_exclusive(v___x_2152_);
if (v_isSharedCheck_2160_ == 0)
{
v___x_2155_ = v___x_2152_;
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_a_2153_);
lean_dec(v___x_2152_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2158_; 
if (v_isShared_2156_ == 0)
{
v___x_2158_ = v___x_2155_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_a_2153_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
else
{
lean_object* v_a_2161_; lean_object* v___x_2163_; uint8_t v_isShared_2164_; uint8_t v_isSharedCheck_2168_; 
v_a_2161_ = lean_ctor_get(v___x_2152_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2152_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2163_ = v___x_2152_;
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
else
{
lean_inc(v_a_2161_);
lean_dec(v___x_2152_);
v___x_2163_ = lean_box(0);
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
v_resetjp_2162_:
{
lean_object* v___x_2166_; 
if (v_isShared_2164_ == 0)
{
v___x_2166_ = v___x_2163_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_a_2161_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___boxed(lean_object* v_type_2169_, lean_object* v_k_2170_, lean_object* v_cleanupAnnotations_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2177_; lean_object* v_res_2178_; 
v_cleanupAnnotations_boxed_2177_ = lean_unbox(v_cleanupAnnotations_2171_);
v_res_2178_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg(v_type_2169_, v_k_2170_, v_cleanupAnnotations_boxed_2177_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
lean_dec(v___y_2173_);
lean_dec_ref(v___y_2172_);
return v_res_2178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1(lean_object* v_00_u03b1_2179_, lean_object* v_type_2180_, lean_object* v_k_2181_, uint8_t v_cleanupAnnotations_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_){
_start:
{
lean_object* v___x_2188_; 
v___x_2188_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg(v_type_2180_, v_k_2181_, v_cleanupAnnotations_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_);
return v___x_2188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___boxed(lean_object* v_00_u03b1_2189_, lean_object* v_type_2190_, lean_object* v_k_2191_, lean_object* v_cleanupAnnotations_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2198_; lean_object* v_res_2199_; 
v_cleanupAnnotations_boxed_2198_ = lean_unbox(v_cleanupAnnotations_2192_);
v_res_2199_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1(v_00_u03b1_2189_, v_type_2190_, v_k_2191_, v_cleanupAnnotations_boxed_2198_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_);
lean_dec(v___y_2196_);
lean_dec_ref(v___y_2195_);
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
return v_res_2199_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__0(lean_object* v_as_2200_, size_t v_i_2201_, size_t v_stop_2202_, lean_object* v_b_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_){
_start:
{
uint8_t v___x_2209_; 
v___x_2209_ = lean_usize_dec_eq(v_i_2201_, v_stop_2202_);
if (v___x_2209_ == 0)
{
size_t v___x_2210_; size_t v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; 
v___x_2210_ = ((size_t)1ULL);
v___x_2211_ = lean_usize_sub(v_i_2201_, v___x_2210_);
v___x_2212_ = lean_array_uget_borrowed(v_as_2200_, v___x_2211_);
lean_inc(v___x_2212_);
v___x_2213_ = lean_infer_type(v___x_2212_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_);
if (lean_obj_tag(v___x_2213_) == 0)
{
lean_object* v_a_2214_; lean_object* v___x_2215_; 
v_a_2214_ = lean_ctor_get(v___x_2213_, 0);
lean_inc(v_a_2214_);
lean_dec_ref_known(v___x_2213_, 1);
v___x_2215_ = l_Lean_Meta_getLevel(v_a_2214_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_);
if (lean_obj_tag(v___x_2215_) == 0)
{
lean_object* v_a_2216_; lean_object* v___x_2217_; 
v_a_2216_ = lean_ctor_get(v___x_2215_, 0);
lean_inc(v_a_2216_);
lean_dec_ref_known(v___x_2215_, 1);
v___x_2217_ = l_Lean_mkLevelIMax_x27(v_a_2216_, v_b_2203_);
v_i_2201_ = v___x_2211_;
v_b_2203_ = v___x_2217_;
goto _start;
}
else
{
lean_dec(v_b_2203_);
return v___x_2215_;
}
}
else
{
lean_object* v_a_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2226_; 
lean_dec(v_b_2203_);
v_a_2219_ = lean_ctor_get(v___x_2213_, 0);
v_isSharedCheck_2226_ = !lean_is_exclusive(v___x_2213_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2221_ = v___x_2213_;
v_isShared_2222_ = v_isSharedCheck_2226_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_a_2219_);
lean_dec(v___x_2213_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2226_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2224_; 
if (v_isShared_2222_ == 0)
{
v___x_2224_ = v___x_2221_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2225_; 
v_reuseFailAlloc_2225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2225_, 0, v_a_2219_);
v___x_2224_ = v_reuseFailAlloc_2225_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
return v___x_2224_;
}
}
}
}
else
{
lean_object* v___x_2227_; 
v___x_2227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2227_, 0, v_b_2203_);
return v___x_2227_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__0___boxed(lean_object* v_as_2228_, lean_object* v_i_2229_, lean_object* v_stop_2230_, lean_object* v_b_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_){
_start:
{
size_t v_i_boxed_2237_; size_t v_stop_boxed_2238_; lean_object* v_res_2239_; 
v_i_boxed_2237_ = lean_unbox_usize(v_i_2229_);
lean_dec(v_i_2229_);
v_stop_boxed_2238_ = lean_unbox_usize(v_stop_2230_);
lean_dec(v_stop_2230_);
v_res_2239_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__0(v_as_2228_, v_i_boxed_2237_, v_stop_boxed_2238_, v_b_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
lean_dec_ref(v_as_2228_);
return v_res_2239_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___lam__0(lean_object* v_xs_2240_, lean_object* v_e_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_){
_start:
{
lean_object* v_a_2248_; lean_object* v___x_2252_; 
v___x_2252_ = l_Lean_Meta_getLevel(v_e_2241_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_);
if (lean_obj_tag(v___x_2252_) == 0)
{
lean_object* v_a_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; uint8_t v___x_2256_; 
v_a_2253_ = lean_ctor_get(v___x_2252_, 0);
lean_inc(v_a_2253_);
lean_dec_ref_known(v___x_2252_, 1);
v___x_2254_ = lean_array_get_size(v_xs_2240_);
v___x_2255_ = lean_unsigned_to_nat(0u);
v___x_2256_ = lean_nat_dec_lt(v___x_2255_, v___x_2254_);
if (v___x_2256_ == 0)
{
v_a_2248_ = v_a_2253_;
goto v___jp_2247_;
}
else
{
size_t v___x_2257_; size_t v___x_2258_; lean_object* v___x_2259_; 
v___x_2257_ = lean_usize_of_nat(v___x_2254_);
v___x_2258_ = ((size_t)0ULL);
v___x_2259_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__0(v_xs_2240_, v___x_2257_, v___x_2258_, v_a_2253_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_);
if (lean_obj_tag(v___x_2259_) == 0)
{
lean_object* v_a_2260_; 
v_a_2260_ = lean_ctor_get(v___x_2259_, 0);
lean_inc(v_a_2260_);
lean_dec_ref_known(v___x_2259_, 1);
v_a_2248_ = v_a_2260_;
goto v___jp_2247_;
}
else
{
lean_object* v_a_2261_; lean_object* v___x_2263_; uint8_t v_isShared_2264_; uint8_t v_isSharedCheck_2268_; 
v_a_2261_ = lean_ctor_get(v___x_2259_, 0);
v_isSharedCheck_2268_ = !lean_is_exclusive(v___x_2259_);
if (v_isSharedCheck_2268_ == 0)
{
v___x_2263_ = v___x_2259_;
v_isShared_2264_ = v_isSharedCheck_2268_;
goto v_resetjp_2262_;
}
else
{
lean_inc(v_a_2261_);
lean_dec(v___x_2259_);
v___x_2263_ = lean_box(0);
v_isShared_2264_ = v_isSharedCheck_2268_;
goto v_resetjp_2262_;
}
v_resetjp_2262_:
{
lean_object* v___x_2266_; 
if (v_isShared_2264_ == 0)
{
v___x_2266_ = v___x_2263_;
goto v_reusejp_2265_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v_a_2261_);
v___x_2266_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2265_;
}
v_reusejp_2265_:
{
return v___x_2266_;
}
}
}
}
}
else
{
lean_object* v_a_2269_; lean_object* v___x_2271_; uint8_t v_isShared_2272_; uint8_t v_isSharedCheck_2276_; 
v_a_2269_ = lean_ctor_get(v___x_2252_, 0);
v_isSharedCheck_2276_ = !lean_is_exclusive(v___x_2252_);
if (v_isSharedCheck_2276_ == 0)
{
v___x_2271_ = v___x_2252_;
v_isShared_2272_ = v_isSharedCheck_2276_;
goto v_resetjp_2270_;
}
else
{
lean_inc(v_a_2269_);
lean_dec(v___x_2252_);
v___x_2271_ = lean_box(0);
v_isShared_2272_ = v_isSharedCheck_2276_;
goto v_resetjp_2270_;
}
v_resetjp_2270_:
{
lean_object* v___x_2274_; 
if (v_isShared_2272_ == 0)
{
v___x_2274_ = v___x_2271_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2275_; 
v_reuseFailAlloc_2275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2275_, 0, v_a_2269_);
v___x_2274_ = v_reuseFailAlloc_2275_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
return v___x_2274_;
}
}
}
v___jp_2247_:
{
lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2249_ = l_Lean_Level_normalize(v_a_2248_);
lean_dec(v_a_2248_);
v___x_2250_ = l_Lean_mkSort(v___x_2249_);
v___x_2251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2250_);
return v___x_2251_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___lam__0___boxed(lean_object* v_xs_2277_, lean_object* v_e_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_){
_start:
{
lean_object* v_res_2284_; 
v_res_2284_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___lam__0(v_xs_2277_, v_e_2278_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_);
lean_dec(v___y_2282_);
lean_dec_ref(v___y_2281_);
lean_dec(v___y_2280_);
lean_dec_ref(v___y_2279_);
lean_dec_ref(v_xs_2277_);
return v_res_2284_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType(lean_object* v_e_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_){
_start:
{
lean_object* v___f_2292_; uint8_t v___x_2293_; lean_object* v___x_2294_; 
v___f_2292_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___closed__0));
v___x_2293_ = 0;
v___x_2294_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg(v_e_2286_, v___f_2292_, v___x_2293_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_);
return v___x_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType___boxed(lean_object* v_e_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_){
_start:
{
lean_object* v_res_2301_; 
v_res_2301_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType(v_e_2295_, v_a_2296_, v_a_2297_, v_a_2298_, v_a_2299_);
lean_dec(v_a_2299_);
lean_dec_ref(v_a_2298_);
lean_dec(v_a_2297_);
lean_dec_ref(v_a_2296_);
return v_res_2301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___redArg(lean_object* v_e_2302_, lean_object* v_k_2303_, uint8_t v_cleanupAnnotations_2304_, uint8_t v_preserveNondepLet_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_){
_start:
{
lean_object* v___f_2311_; uint8_t v___x_2312_; uint8_t v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___f_2311_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2311_, 0, v_k_2303_);
v___x_2312_ = 1;
v___x_2313_ = 0;
v___x_2314_ = lean_box(0);
v___x_2315_ = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_2302_, v___x_2312_, v___x_2312_, v_preserveNondepLet_2305_, v___x_2313_, v___x_2314_, v___f_2311_, v_cleanupAnnotations_2304_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_);
if (lean_obj_tag(v___x_2315_) == 0)
{
lean_object* v_a_2316_; lean_object* v___x_2318_; uint8_t v_isShared_2319_; uint8_t v_isSharedCheck_2323_; 
v_a_2316_ = lean_ctor_get(v___x_2315_, 0);
v_isSharedCheck_2323_ = !lean_is_exclusive(v___x_2315_);
if (v_isSharedCheck_2323_ == 0)
{
v___x_2318_ = v___x_2315_;
v_isShared_2319_ = v_isSharedCheck_2323_;
goto v_resetjp_2317_;
}
else
{
lean_inc(v_a_2316_);
lean_dec(v___x_2315_);
v___x_2318_ = lean_box(0);
v_isShared_2319_ = v_isSharedCheck_2323_;
goto v_resetjp_2317_;
}
v_resetjp_2317_:
{
lean_object* v___x_2321_; 
if (v_isShared_2319_ == 0)
{
v___x_2321_ = v___x_2318_;
goto v_reusejp_2320_;
}
else
{
lean_object* v_reuseFailAlloc_2322_; 
v_reuseFailAlloc_2322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2322_, 0, v_a_2316_);
v___x_2321_ = v_reuseFailAlloc_2322_;
goto v_reusejp_2320_;
}
v_reusejp_2320_:
{
return v___x_2321_;
}
}
}
else
{
lean_object* v_a_2324_; lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2331_; 
v_a_2324_ = lean_ctor_get(v___x_2315_, 0);
v_isSharedCheck_2331_ = !lean_is_exclusive(v___x_2315_);
if (v_isSharedCheck_2331_ == 0)
{
v___x_2326_ = v___x_2315_;
v_isShared_2327_ = v_isSharedCheck_2331_;
goto v_resetjp_2325_;
}
else
{
lean_inc(v_a_2324_);
lean_dec(v___x_2315_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2331_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
lean_object* v___x_2329_; 
if (v_isShared_2327_ == 0)
{
v___x_2329_ = v___x_2326_;
goto v_reusejp_2328_;
}
else
{
lean_object* v_reuseFailAlloc_2330_; 
v_reuseFailAlloc_2330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2330_, 0, v_a_2324_);
v___x_2329_ = v_reuseFailAlloc_2330_;
goto v_reusejp_2328_;
}
v_reusejp_2328_:
{
return v___x_2329_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___redArg___boxed(lean_object* v_e_2332_, lean_object* v_k_2333_, lean_object* v_cleanupAnnotations_2334_, lean_object* v_preserveNondepLet_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2341_; uint8_t v_preserveNondepLet_boxed_2342_; lean_object* v_res_2343_; 
v_cleanupAnnotations_boxed_2341_ = lean_unbox(v_cleanupAnnotations_2334_);
v_preserveNondepLet_boxed_2342_ = lean_unbox(v_preserveNondepLet_2335_);
v_res_2343_ = l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___redArg(v_e_2332_, v_k_2333_, v_cleanupAnnotations_boxed_2341_, v_preserveNondepLet_boxed_2342_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_);
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
return v_res_2343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0(lean_object* v_00_u03b1_2344_, lean_object* v_e_2345_, lean_object* v_k_2346_, uint8_t v_cleanupAnnotations_2347_, uint8_t v_preserveNondepLet_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_){
_start:
{
lean_object* v___x_2354_; 
v___x_2354_ = l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___redArg(v_e_2345_, v_k_2346_, v_cleanupAnnotations_2347_, v_preserveNondepLet_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_);
return v___x_2354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___boxed(lean_object* v_00_u03b1_2355_, lean_object* v_e_2356_, lean_object* v_k_2357_, lean_object* v_cleanupAnnotations_2358_, lean_object* v_preserveNondepLet_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_2365_; uint8_t v_preserveNondepLet_boxed_2366_; lean_object* v_res_2367_; 
v_cleanupAnnotations_boxed_2365_ = lean_unbox(v_cleanupAnnotations_2358_);
v_preserveNondepLet_boxed_2366_ = lean_unbox(v_preserveNondepLet_2359_);
v_res_2367_ = l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0(v_00_u03b1_2355_, v_e_2356_, v_k_2357_, v_cleanupAnnotations_boxed_2365_, v_preserveNondepLet_boxed_2366_, v___y_2360_, v___y_2361_, v___y_2362_, v___y_2363_);
lean_dec(v___y_2363_);
lean_dec_ref(v___y_2362_);
lean_dec(v___y_2361_);
lean_dec_ref(v___y_2360_);
return v_res_2367_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___lam__0(lean_object* v_xs_2368_, lean_object* v_e_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_){
_start:
{
lean_object* v___x_2375_; 
v___x_2375_ = lean_infer_type(v_e_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
if (lean_obj_tag(v___x_2375_) == 0)
{
lean_object* v_a_2376_; uint8_t v___x_2377_; uint8_t v___x_2378_; uint8_t v___x_2379_; lean_object* v___x_2380_; 
v_a_2376_ = lean_ctor_get(v___x_2375_, 0);
lean_inc(v_a_2376_);
lean_dec_ref_known(v___x_2375_, 1);
v___x_2377_ = 0;
v___x_2378_ = 1;
v___x_2379_ = 1;
v___x_2380_ = l_Lean_Meta_mkForallFVars(v_xs_2368_, v_a_2376_, v___x_2377_, v___x_2378_, v___x_2377_, v___x_2379_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
return v___x_2380_;
}
else
{
return v___x_2375_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___lam__0___boxed(lean_object* v_xs_2381_, lean_object* v_e_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_){
_start:
{
lean_object* v_res_2388_; 
v_res_2388_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___lam__0(v_xs_2381_, v_e_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_);
lean_dec(v___y_2386_);
lean_dec_ref(v___y_2385_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec_ref(v_xs_2381_);
return v_res_2388_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType(lean_object* v_e_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_, lean_object* v_a_2393_, lean_object* v_a_2394_){
_start:
{
lean_object* v___f_2396_; uint8_t v___x_2397_; uint8_t v___x_2398_; lean_object* v___x_2399_; 
v___f_2396_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___closed__0));
v___x_2397_ = 0;
v___x_2398_ = 1;
v___x_2399_ = l_Lean_Meta_lambdaLetTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType_spec__0___redArg(v_e_2390_, v___f_2396_, v___x_2397_, v___x_2398_, v_a_2391_, v_a_2392_, v_a_2393_, v_a_2394_);
return v___x_2399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType___boxed(lean_object* v_e_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_){
_start:
{
lean_object* v_res_2406_; 
v_res_2406_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType(v_e_2400_, v_a_2401_, v_a_2402_, v_a_2403_, v_a_2404_);
lean_dec(v_a_2404_);
lean_dec_ref(v_a_2403_);
lean_dec(v_a_2402_);
lean_dec_ref(v_a_2401_);
return v_res_2406_;
}
}
static lean_object* _init_l_Lean_Meta_throwUnknownMVar___redArg___closed__1(void){
_start:
{
lean_object* v___x_2408_; lean_object* v___x_2409_; 
v___x_2408_ = ((lean_object*)(l_Lean_Meta_throwUnknownMVar___redArg___closed__0));
v___x_2409_ = l_Lean_stringToMessageData(v___x_2408_);
return v___x_2409_;
}
}
static lean_object* _init_l_Lean_Meta_throwUnknownMVar___redArg___closed__3(void){
_start:
{
lean_object* v___x_2411_; lean_object* v___x_2412_; 
v___x_2411_ = ((lean_object*)(l_Lean_Meta_throwUnknownMVar___redArg___closed__2));
v___x_2412_ = l_Lean_stringToMessageData(v___x_2411_);
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwUnknownMVar___redArg(lean_object* v_mvarId_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_){
_start:
{
lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2419_ = lean_obj_once(&l_Lean_Meta_throwUnknownMVar___redArg___closed__1, &l_Lean_Meta_throwUnknownMVar___redArg___closed__1_once, _init_l_Lean_Meta_throwUnknownMVar___redArg___closed__1);
v___x_2420_ = l_Lean_MessageData_ofName(v_mvarId_2413_);
v___x_2421_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2421_, 0, v___x_2419_);
lean_ctor_set(v___x_2421_, 1, v___x_2420_);
v___x_2422_ = lean_obj_once(&l_Lean_Meta_throwUnknownMVar___redArg___closed__3, &l_Lean_Meta_throwUnknownMVar___redArg___closed__3_once, _init_l_Lean_Meta_throwUnknownMVar___redArg___closed__3);
v___x_2423_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2423_, 0, v___x_2421_);
lean_ctor_set(v___x_2423_, 1, v___x_2422_);
v___x_2424_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_2423_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_);
return v___x_2424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwUnknownMVar___redArg___boxed(lean_object* v_mvarId_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_){
_start:
{
lean_object* v_res_2431_; 
v_res_2431_ = l_Lean_Meta_throwUnknownMVar___redArg(v_mvarId_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_);
lean_dec(v_a_2429_);
lean_dec_ref(v_a_2428_);
lean_dec(v_a_2427_);
lean_dec_ref(v_a_2426_);
return v_res_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwUnknownMVar(lean_object* v_00_u03b1_2432_, lean_object* v_mvarId_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_){
_start:
{
lean_object* v___x_2439_; 
v___x_2439_ = l_Lean_Meta_throwUnknownMVar___redArg(v_mvarId_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_);
return v___x_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwUnknownMVar___boxed(lean_object* v_00_u03b1_2440_, lean_object* v_mvarId_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_){
_start:
{
lean_object* v_res_2447_; 
v_res_2447_ = l_Lean_Meta_throwUnknownMVar(v_00_u03b1_2440_, v_mvarId_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_);
lean_dec(v_a_2445_);
lean_dec_ref(v_a_2444_);
lean_dec(v_a_2443_);
lean_dec_ref(v_a_2442_);
return v_res_2447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(lean_object* v_mvarId_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_){
_start:
{
lean_object* v___x_2454_; lean_object* v_mctx_2455_; lean_object* v___x_2456_; 
v___x_2454_ = lean_st_ref_get(v_a_2450_);
v_mctx_2455_ = lean_ctor_get(v___x_2454_, 0);
lean_inc_ref(v_mctx_2455_);
lean_dec(v___x_2454_);
v___x_2456_ = l_Lean_MetavarContext_findDecl_x3f(v_mctx_2455_, v_mvarId_2448_);
lean_dec_ref(v_mctx_2455_);
if (lean_obj_tag(v___x_2456_) == 0)
{
lean_object* v___x_2457_; 
v___x_2457_ = l_Lean_Meta_throwUnknownMVar___redArg(v_mvarId_2448_, v_a_2449_, v_a_2450_, v_a_2451_, v_a_2452_);
return v___x_2457_;
}
else
{
lean_object* v_val_2458_; lean_object* v___x_2460_; uint8_t v_isShared_2461_; uint8_t v_isSharedCheck_2466_; 
lean_dec(v_mvarId_2448_);
v_val_2458_ = lean_ctor_get(v___x_2456_, 0);
v_isSharedCheck_2466_ = !lean_is_exclusive(v___x_2456_);
if (v_isSharedCheck_2466_ == 0)
{
v___x_2460_ = v___x_2456_;
v_isShared_2461_ = v_isSharedCheck_2466_;
goto v_resetjp_2459_;
}
else
{
lean_inc(v_val_2458_);
lean_dec(v___x_2456_);
v___x_2460_ = lean_box(0);
v_isShared_2461_ = v_isSharedCheck_2466_;
goto v_resetjp_2459_;
}
v_resetjp_2459_:
{
lean_object* v_type_2462_; lean_object* v___x_2464_; 
v_type_2462_ = lean_ctor_get(v_val_2458_, 2);
lean_inc_ref(v_type_2462_);
lean_dec(v_val_2458_);
if (v_isShared_2461_ == 0)
{
lean_ctor_set_tag(v___x_2460_, 0);
lean_ctor_set(v___x_2460_, 0, v_type_2462_);
v___x_2464_ = v___x_2460_;
goto v_reusejp_2463_;
}
else
{
lean_object* v_reuseFailAlloc_2465_; 
v_reuseFailAlloc_2465_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2465_, 0, v_type_2462_);
v___x_2464_ = v_reuseFailAlloc_2465_;
goto v_reusejp_2463_;
}
v_reusejp_2463_:
{
return v___x_2464_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType___boxed(lean_object* v_mvarId_2467_, lean_object* v_a_2468_, lean_object* v_a_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_){
_start:
{
lean_object* v_res_2473_; 
v_res_2473_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(v_mvarId_2467_, v_a_2468_, v_a_2469_, v_a_2470_, v_a_2471_);
lean_dec(v_a_2471_);
lean_dec_ref(v_a_2470_);
lean_dec(v_a_2469_);
lean_dec_ref(v_a_2468_);
return v_res_2473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(lean_object* v_fvarId_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_){
_start:
{
lean_object* v_lctx_2479_; lean_object* v___x_2480_; 
v_lctx_2479_ = lean_ctor_get(v_a_2475_, 2);
v___x_2480_ = lean_local_ctx_find(v_lctx_2479_, v_fvarId_2474_);
if (lean_obj_tag(v___x_2480_) == 0)
{
lean_object* v___x_2481_; 
v___x_2481_ = l_Lean_FVarId_throwUnknown___redArg(v_fvarId_2474_, v_a_2476_, v_a_2477_);
return v___x_2481_;
}
else
{
lean_object* v_val_2482_; lean_object* v___x_2484_; uint8_t v_isShared_2485_; uint8_t v_isSharedCheck_2490_; 
lean_dec(v_fvarId_2474_);
v_val_2482_ = lean_ctor_get(v___x_2480_, 0);
v_isSharedCheck_2490_ = !lean_is_exclusive(v___x_2480_);
if (v_isSharedCheck_2490_ == 0)
{
v___x_2484_ = v___x_2480_;
v_isShared_2485_ = v_isSharedCheck_2490_;
goto v_resetjp_2483_;
}
else
{
lean_inc(v_val_2482_);
lean_dec(v___x_2480_);
v___x_2484_ = lean_box(0);
v_isShared_2485_ = v_isSharedCheck_2490_;
goto v_resetjp_2483_;
}
v_resetjp_2483_:
{
lean_object* v___x_2486_; lean_object* v___x_2488_; 
v___x_2486_ = l_Lean_LocalDecl_type(v_val_2482_);
lean_dec(v_val_2482_);
if (v_isShared_2485_ == 0)
{
lean_ctor_set_tag(v___x_2484_, 0);
lean_ctor_set(v___x_2484_, 0, v___x_2486_);
v___x_2488_ = v___x_2484_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v___x_2486_);
v___x_2488_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
return v___x_2488_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg___boxed(lean_object* v_fvarId_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_){
_start:
{
lean_object* v_res_2496_; 
v_res_2496_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_2491_, v_a_2492_, v_a_2493_, v_a_2494_);
lean_dec(v_a_2494_);
lean_dec_ref(v_a_2493_);
lean_dec_ref(v_a_2492_);
return v_res_2496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType(lean_object* v_fvarId_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_){
_start:
{
lean_object* v___x_2503_; 
v___x_2503_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_2497_, v_a_2498_, v_a_2500_, v_a_2501_);
return v___x_2503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___boxed(lean_object* v_fvarId_2504_, lean_object* v_a_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_){
_start:
{
lean_object* v_res_2510_; 
v_res_2510_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType(v_fvarId_2504_, v_a_2505_, v_a_2506_, v_a_2507_, v_a_2508_);
lean_dec(v_a_2508_);
lean_dec_ref(v_a_2507_);
lean_dec(v_a_2506_);
lean_dec_ref(v_a_2505_);
return v_res_2510_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___lam__0(lean_object* v_a_2511_, lean_object* v_b_2512_){
_start:
{
lean_object* v_expr_2513_; uint64_t v_configKey_2514_; lean_object* v_expr_2515_; uint64_t v_configKey_2516_; uint64_t v___x_2517_; uint64_t v___x_2518_; uint64_t v___x_2519_; uint64_t v___x_2520_; uint8_t v___x_2521_; 
v_expr_2513_ = lean_ctor_get(v_a_2511_, 0);
v_configKey_2514_ = lean_ctor_get_uint64(v_a_2511_, sizeof(void*)*1);
v_expr_2515_ = lean_ctor_get(v_b_2512_, 0);
v_configKey_2516_ = lean_ctor_get_uint64(v_b_2512_, sizeof(void*)*1);
v___x_2517_ = l_Lean_Expr_hash(v_expr_2513_);
v___x_2518_ = lean_uint64_mix_hash(v___x_2517_, v_configKey_2514_);
v___x_2519_ = l_Lean_Expr_hash(v_expr_2515_);
v___x_2520_ = lean_uint64_mix_hash(v___x_2519_, v_configKey_2516_);
v___x_2521_ = lean_uint64_dec_eq(v___x_2518_, v___x_2520_);
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___lam__0___boxed(lean_object* v_a_2522_, lean_object* v_b_2523_){
_start:
{
uint8_t v_res_2524_; lean_object* v_r_2525_; 
v_res_2524_ = l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___lam__0(v_a_2522_, v_b_2523_);
lean_dec_ref(v_b_2523_);
lean_dec_ref(v_a_2522_);
v_r_2525_ = lean_box(v_res_2524_);
return v_r_2525_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__0(void){
_start:
{
lean_object* v___x_2526_; 
v___x_2526_ = l_instMonadEIO___redArg();
return v___x_2526_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1(void){
_start:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; 
v___x_2527_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__0, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__0_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__0);
v___x_2528_ = l_StateRefT_x27_instMonad___redArg(v___x_2527_);
return v___x_2528_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4(void){
_start:
{
lean_object* v___x_2531_; 
v___x_2531_ = l_instMonadExceptOfEIO___redArg();
return v___x_2531_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__5(void){
_start:
{
lean_object* v___x_2532_; lean_object* v___f_2533_; 
v___x_2532_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4);
v___f_2533_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2533_, 0, v___x_2532_);
return v___f_2533_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__6(void){
_start:
{
lean_object* v___x_2534_; lean_object* v___f_2535_; 
v___x_2534_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__4);
v___f_2535_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2535_, 0, v___x_2534_);
return v___f_2535_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7(void){
_start:
{
lean_object* v___f_2536_; lean_object* v___f_2537_; lean_object* v___x_2538_; 
v___f_2536_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__6, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__6_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__6);
v___f_2537_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__5, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__5_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__5);
v___x_2538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___f_2537_);
lean_ctor_set(v___x_2538_, 1, v___f_2536_);
return v___x_2538_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__8(void){
_start:
{
lean_object* v___x_2539_; lean_object* v___f_2540_; 
v___x_2539_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7);
v___f_2540_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_2540_, 0, v___x_2539_);
return v___f_2540_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__9(void){
_start:
{
lean_object* v___x_2541_; lean_object* v___f_2542_; 
v___x_2541_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__7);
v___f_2542_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_2542_, 0, v___x_2541_);
return v___f_2542_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10(void){
_start:
{
lean_object* v___f_2543_; lean_object* v___f_2544_; lean_object* v___x_2545_; 
v___f_2543_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__9, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__9_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__9);
v___f_2544_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__8, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__8_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__8);
v___x_2545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2545_, 0, v___f_2544_);
lean_ctor_set(v___x_2545_, 1, v___f_2543_);
return v___x_2545_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache(lean_object* v_e_2548_, lean_object* v_inferType_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_){
_start:
{
uint8_t v_cacheInferType_2594_; 
v_cacheInferType_2594_ = lean_ctor_get_uint8(v_a_2550_, sizeof(void*)*7 + 3);
if (v_cacheInferType_2594_ == 0)
{
lean_dec_ref(v_e_2548_);
goto v___jp_2555_;
}
else
{
uint8_t v___x_2595_; 
v___x_2595_ = l_Lean_Expr_hasMVar(v_e_2548_);
if (v___x_2595_ == 0)
{
lean_object* v___f_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; 
v___f_2596_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__11));
v___x_2597_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__12));
v___x_2598_ = l_Lean_Meta_mkExprConfigCacheKey___redArg(v_e_2548_, v_a_2550_);
if (lean_obj_tag(v___x_2598_) == 0)
{
lean_object* v_a_2599_; lean_object* v___x_2601_; uint8_t v_isShared_2602_; uint8_t v_isSharedCheck_2726_; 
v_a_2599_ = lean_ctor_get(v___x_2598_, 0);
v_isSharedCheck_2726_ = !lean_is_exclusive(v___x_2598_);
if (v_isSharedCheck_2726_ == 0)
{
v___x_2601_ = v___x_2598_;
v_isShared_2602_ = v_isSharedCheck_2726_;
goto v_resetjp_2600_;
}
else
{
lean_inc(v_a_2599_);
lean_dec(v___x_2598_);
v___x_2601_ = lean_box(0);
v_isShared_2602_ = v_isSharedCheck_2726_;
goto v_resetjp_2600_;
}
v_resetjp_2600_:
{
lean_object* v___x_2680_; lean_object* v_cache_2681_; lean_object* v_inferType_2682_; lean_object* v___x_2683_; 
v___x_2680_ = lean_st_ref_get(v_a_2551_);
v_cache_2681_ = lean_ctor_get(v___x_2680_, 1);
lean_inc_ref(v_cache_2681_);
lean_dec(v___x_2680_);
v_inferType_2682_ = lean_ctor_get(v_cache_2681_, 0);
lean_inc_ref(v_inferType_2682_);
lean_dec_ref(v_cache_2681_);
lean_inc(v_a_2599_);
v___x_2683_ = l_Lean_PersistentHashMap_findEntry_x3f___redArg(v___f_2596_, v___x_2597_, v_inferType_2682_, v_a_2599_);
if (lean_obj_tag(v___x_2683_) == 0)
{
lean_dec_ref(v_inferType_2682_);
lean_del_object(v___x_2601_);
goto v___jp_2644_;
}
else
{
lean_object* v_val_2684_; lean_object* v_fst_2685_; lean_object* v_snd_2686_; lean_object* v_expr_2687_; uint64_t v_configKey_2688_; lean_object* v_expr_2689_; uint64_t v_configKey_2690_; uint8_t v___x_2691_; 
v_val_2684_ = lean_ctor_get(v___x_2683_, 0);
lean_inc(v_val_2684_);
lean_dec_ref_known(v___x_2683_, 1);
v_fst_2685_ = lean_ctor_get(v_val_2684_, 0);
lean_inc(v_fst_2685_);
v_snd_2686_ = lean_ctor_get(v_val_2684_, 1);
lean_inc(v_snd_2686_);
lean_dec(v_val_2684_);
v_expr_2687_ = lean_ctor_get(v_a_2599_, 0);
v_configKey_2688_ = lean_ctor_get_uint64(v_a_2599_, sizeof(void*)*1);
v_expr_2689_ = lean_ctor_get(v_fst_2685_, 0);
lean_inc_ref(v_expr_2689_);
v_configKey_2690_ = lean_ctor_get_uint64(v_fst_2685_, sizeof(void*)*1);
lean_dec(v_fst_2685_);
v___x_2691_ = lean_uint64_dec_eq(v_configKey_2688_, v_configKey_2690_);
if (v___x_2691_ == 0)
{
lean_dec_ref(v_expr_2689_);
lean_dec(v_snd_2686_);
lean_dec_ref(v_inferType_2682_);
lean_del_object(v___x_2601_);
goto v___jp_2644_;
}
else
{
size_t v___x_2692_; uint8_t v___x_2693_; 
v___x_2692_ = ((size_t)64ULL);
v___x_2693_ = lean_expr_equal_budgeted(v_expr_2687_, v_expr_2689_, v___x_2692_);
lean_dec_ref(v_expr_2689_);
switch(v___x_2693_)
{
case 0:
{
lean_dec(v_snd_2686_);
lean_dec_ref(v_inferType_2682_);
lean_del_object(v___x_2601_);
goto v___jp_2644_;
}
case 1:
{
lean_object* v___x_2695_; 
lean_dec_ref(v_inferType_2682_);
lean_dec(v_a_2599_);
lean_dec_ref(v_inferType_2549_);
if (v_isShared_2602_ == 0)
{
lean_ctor_set(v___x_2601_, 0, v_snd_2686_);
v___x_2695_ = v___x_2601_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v_snd_2686_);
v___x_2695_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
return v___x_2695_;
}
}
default: 
{
lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v_cache_2699_; lean_object* v_mctx_2700_; lean_object* v_zetaDeltaFVarIds_2701_; lean_object* v_postponed_2702_; lean_object* v_diag_2703_; lean_object* v___x_2705_; uint8_t v_isShared_2706_; uint8_t v_isSharedCheck_2725_; 
lean_dec(v_snd_2686_);
lean_del_object(v___x_2601_);
lean_inc(v_a_2599_);
v___x_2697_ = l_Lean_PersistentHashMap_erase___redArg(v___f_2596_, v___x_2597_, v_inferType_2682_, v_a_2599_);
v___x_2698_ = lean_st_ref_take(v_a_2551_);
v_cache_2699_ = lean_ctor_get(v___x_2698_, 1);
v_mctx_2700_ = lean_ctor_get(v___x_2698_, 0);
v_zetaDeltaFVarIds_2701_ = lean_ctor_get(v___x_2698_, 2);
v_postponed_2702_ = lean_ctor_get(v___x_2698_, 3);
v_diag_2703_ = lean_ctor_get(v___x_2698_, 4);
v_isSharedCheck_2725_ = !lean_is_exclusive(v___x_2698_);
if (v_isSharedCheck_2725_ == 0)
{
v___x_2705_ = v___x_2698_;
v_isShared_2706_ = v_isSharedCheck_2725_;
goto v_resetjp_2704_;
}
else
{
lean_inc(v_diag_2703_);
lean_inc(v_postponed_2702_);
lean_inc(v_zetaDeltaFVarIds_2701_);
lean_inc(v_cache_2699_);
lean_inc(v_mctx_2700_);
lean_dec(v___x_2698_);
v___x_2705_ = lean_box(0);
v_isShared_2706_ = v_isSharedCheck_2725_;
goto v_resetjp_2704_;
}
v_resetjp_2704_:
{
lean_object* v_funInfo_2707_; lean_object* v_synthInstance_2708_; lean_object* v_whnf_2709_; lean_object* v_defEqTrans_2710_; lean_object* v_defEqPerm_2711_; lean_object* v_unfold_2712_; lean_object* v___x_2714_; uint8_t v_isShared_2715_; uint8_t v_isSharedCheck_2723_; 
v_funInfo_2707_ = lean_ctor_get(v_cache_2699_, 1);
v_synthInstance_2708_ = lean_ctor_get(v_cache_2699_, 2);
v_whnf_2709_ = lean_ctor_get(v_cache_2699_, 3);
v_defEqTrans_2710_ = lean_ctor_get(v_cache_2699_, 4);
v_defEqPerm_2711_ = lean_ctor_get(v_cache_2699_, 5);
v_unfold_2712_ = lean_ctor_get(v_cache_2699_, 6);
v_isSharedCheck_2723_ = !lean_is_exclusive(v_cache_2699_);
if (v_isSharedCheck_2723_ == 0)
{
lean_object* v_unused_2724_; 
v_unused_2724_ = lean_ctor_get(v_cache_2699_, 0);
lean_dec(v_unused_2724_);
v___x_2714_ = v_cache_2699_;
v_isShared_2715_ = v_isSharedCheck_2723_;
goto v_resetjp_2713_;
}
else
{
lean_inc(v_unfold_2712_);
lean_inc(v_defEqPerm_2711_);
lean_inc(v_defEqTrans_2710_);
lean_inc(v_whnf_2709_);
lean_inc(v_synthInstance_2708_);
lean_inc(v_funInfo_2707_);
lean_dec(v_cache_2699_);
v___x_2714_ = lean_box(0);
v_isShared_2715_ = v_isSharedCheck_2723_;
goto v_resetjp_2713_;
}
v_resetjp_2713_:
{
lean_object* v___x_2717_; 
if (v_isShared_2715_ == 0)
{
lean_ctor_set(v___x_2714_, 0, v___x_2697_);
v___x_2717_ = v___x_2714_;
goto v_reusejp_2716_;
}
else
{
lean_object* v_reuseFailAlloc_2722_; 
v_reuseFailAlloc_2722_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_2722_, 0, v___x_2697_);
lean_ctor_set(v_reuseFailAlloc_2722_, 1, v_funInfo_2707_);
lean_ctor_set(v_reuseFailAlloc_2722_, 2, v_synthInstance_2708_);
lean_ctor_set(v_reuseFailAlloc_2722_, 3, v_whnf_2709_);
lean_ctor_set(v_reuseFailAlloc_2722_, 4, v_defEqTrans_2710_);
lean_ctor_set(v_reuseFailAlloc_2722_, 5, v_defEqPerm_2711_);
lean_ctor_set(v_reuseFailAlloc_2722_, 6, v_unfold_2712_);
v___x_2717_ = v_reuseFailAlloc_2722_;
goto v_reusejp_2716_;
}
v_reusejp_2716_:
{
lean_object* v___x_2719_; 
if (v_isShared_2706_ == 0)
{
lean_ctor_set(v___x_2705_, 1, v___x_2717_);
v___x_2719_ = v___x_2705_;
goto v_reusejp_2718_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v_mctx_2700_);
lean_ctor_set(v_reuseFailAlloc_2721_, 1, v___x_2717_);
lean_ctor_set(v_reuseFailAlloc_2721_, 2, v_zetaDeltaFVarIds_2701_);
lean_ctor_set(v_reuseFailAlloc_2721_, 3, v_postponed_2702_);
lean_ctor_set(v_reuseFailAlloc_2721_, 4, v_diag_2703_);
v___x_2719_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2718_;
}
v_reusejp_2718_:
{
lean_object* v___x_2720_; 
v___x_2720_ = lean_st_ref_put(v_a_2551_, v___x_2719_);
goto v___jp_2644_;
}
}
}
}
}
}
}
}
v___jp_2603_:
{
lean_object* v___x_2604_; 
lean_inc(v_a_2553_);
lean_inc_ref(v_a_2552_);
lean_inc(v_a_2551_);
lean_inc_ref(v_a_2550_);
v___x_2604_ = lean_apply_5(v_inferType_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, lean_box(0));
if (lean_obj_tag(v___x_2604_) == 0)
{
lean_object* v_a_2605_; uint8_t v___x_2606_; 
v_a_2605_ = lean_ctor_get(v___x_2604_, 0);
lean_inc(v_a_2605_);
v___x_2606_ = l_Lean_Expr_hasMVar(v_a_2605_);
if (v___x_2606_ == 0)
{
lean_object* v___x_2608_; uint8_t v_isShared_2609_; uint8_t v_isSharedCheck_2642_; 
v_isSharedCheck_2642_ = !lean_is_exclusive(v___x_2604_);
if (v_isSharedCheck_2642_ == 0)
{
lean_object* v_unused_2643_; 
v_unused_2643_ = lean_ctor_get(v___x_2604_, 0);
lean_dec(v_unused_2643_);
v___x_2608_ = v___x_2604_;
v_isShared_2609_ = v_isSharedCheck_2642_;
goto v_resetjp_2607_;
}
else
{
lean_dec(v___x_2604_);
v___x_2608_ = lean_box(0);
v_isShared_2609_ = v_isSharedCheck_2642_;
goto v_resetjp_2607_;
}
v_resetjp_2607_:
{
lean_object* v___x_2610_; lean_object* v_cache_2611_; lean_object* v_mctx_2612_; lean_object* v_zetaDeltaFVarIds_2613_; lean_object* v_postponed_2614_; lean_object* v_diag_2615_; lean_object* v___x_2617_; uint8_t v_isShared_2618_; uint8_t v_isSharedCheck_2641_; 
v___x_2610_ = lean_st_ref_take(v_a_2551_);
v_cache_2611_ = lean_ctor_get(v___x_2610_, 1);
v_mctx_2612_ = lean_ctor_get(v___x_2610_, 0);
v_zetaDeltaFVarIds_2613_ = lean_ctor_get(v___x_2610_, 2);
v_postponed_2614_ = lean_ctor_get(v___x_2610_, 3);
v_diag_2615_ = lean_ctor_get(v___x_2610_, 4);
v_isSharedCheck_2641_ = !lean_is_exclusive(v___x_2610_);
if (v_isSharedCheck_2641_ == 0)
{
v___x_2617_ = v___x_2610_;
v_isShared_2618_ = v_isSharedCheck_2641_;
goto v_resetjp_2616_;
}
else
{
lean_inc(v_diag_2615_);
lean_inc(v_postponed_2614_);
lean_inc(v_zetaDeltaFVarIds_2613_);
lean_inc(v_cache_2611_);
lean_inc(v_mctx_2612_);
lean_dec(v___x_2610_);
v___x_2617_ = lean_box(0);
v_isShared_2618_ = v_isSharedCheck_2641_;
goto v_resetjp_2616_;
}
v_resetjp_2616_:
{
lean_object* v_inferType_2619_; lean_object* v_funInfo_2620_; lean_object* v_synthInstance_2621_; lean_object* v_whnf_2622_; lean_object* v_defEqTrans_2623_; lean_object* v_defEqPerm_2624_; lean_object* v_unfold_2625_; lean_object* v___x_2627_; uint8_t v_isShared_2628_; uint8_t v_isSharedCheck_2640_; 
v_inferType_2619_ = lean_ctor_get(v_cache_2611_, 0);
v_funInfo_2620_ = lean_ctor_get(v_cache_2611_, 1);
v_synthInstance_2621_ = lean_ctor_get(v_cache_2611_, 2);
v_whnf_2622_ = lean_ctor_get(v_cache_2611_, 3);
v_defEqTrans_2623_ = lean_ctor_get(v_cache_2611_, 4);
v_defEqPerm_2624_ = lean_ctor_get(v_cache_2611_, 5);
v_unfold_2625_ = lean_ctor_get(v_cache_2611_, 6);
v_isSharedCheck_2640_ = !lean_is_exclusive(v_cache_2611_);
if (v_isSharedCheck_2640_ == 0)
{
v___x_2627_ = v_cache_2611_;
v_isShared_2628_ = v_isSharedCheck_2640_;
goto v_resetjp_2626_;
}
else
{
lean_inc(v_unfold_2625_);
lean_inc(v_defEqPerm_2624_);
lean_inc(v_defEqTrans_2623_);
lean_inc(v_whnf_2622_);
lean_inc(v_synthInstance_2621_);
lean_inc(v_funInfo_2620_);
lean_inc(v_inferType_2619_);
lean_dec(v_cache_2611_);
v___x_2627_ = lean_box(0);
v_isShared_2628_ = v_isSharedCheck_2640_;
goto v_resetjp_2626_;
}
v_resetjp_2626_:
{
lean_object* v___x_2629_; lean_object* v___x_2631_; 
lean_inc(v_a_2605_);
v___x_2629_ = l_Lean_PersistentHashMap_insert___redArg(v___f_2596_, v___x_2597_, v_inferType_2619_, v_a_2599_, v_a_2605_);
if (v_isShared_2628_ == 0)
{
lean_ctor_set(v___x_2627_, 0, v___x_2629_);
v___x_2631_ = v___x_2627_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2639_; 
v_reuseFailAlloc_2639_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_2639_, 0, v___x_2629_);
lean_ctor_set(v_reuseFailAlloc_2639_, 1, v_funInfo_2620_);
lean_ctor_set(v_reuseFailAlloc_2639_, 2, v_synthInstance_2621_);
lean_ctor_set(v_reuseFailAlloc_2639_, 3, v_whnf_2622_);
lean_ctor_set(v_reuseFailAlloc_2639_, 4, v_defEqTrans_2623_);
lean_ctor_set(v_reuseFailAlloc_2639_, 5, v_defEqPerm_2624_);
lean_ctor_set(v_reuseFailAlloc_2639_, 6, v_unfold_2625_);
v___x_2631_ = v_reuseFailAlloc_2639_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
lean_object* v___x_2633_; 
if (v_isShared_2618_ == 0)
{
lean_ctor_set(v___x_2617_, 1, v___x_2631_);
v___x_2633_ = v___x_2617_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2638_; 
v_reuseFailAlloc_2638_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2638_, 0, v_mctx_2612_);
lean_ctor_set(v_reuseFailAlloc_2638_, 1, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2638_, 2, v_zetaDeltaFVarIds_2613_);
lean_ctor_set(v_reuseFailAlloc_2638_, 3, v_postponed_2614_);
lean_ctor_set(v_reuseFailAlloc_2638_, 4, v_diag_2615_);
v___x_2633_ = v_reuseFailAlloc_2638_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
lean_object* v___x_2634_; lean_object* v___x_2636_; 
v___x_2634_ = lean_st_ref_put(v_a_2551_, v___x_2633_);
if (v_isShared_2609_ == 0)
{
v___x_2636_ = v___x_2608_;
goto v_reusejp_2635_;
}
else
{
lean_object* v_reuseFailAlloc_2637_; 
v_reuseFailAlloc_2637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2637_, 0, v_a_2605_);
v___x_2636_ = v_reuseFailAlloc_2637_;
goto v_reusejp_2635_;
}
v_reusejp_2635_:
{
return v___x_2636_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_2605_);
lean_dec(v_a_2599_);
return v___x_2604_;
}
}
else
{
lean_dec(v_a_2599_);
return v___x_2604_;
}
}
v___jp_2644_:
{
lean_object* v___x_2645_; lean_object* v_toApplicative_2646_; lean_object* v_toFunctor_2647_; lean_object* v_toSeq_2648_; lean_object* v_toSeqLeft_2649_; lean_object* v_toSeqRight_2650_; lean_object* v___f_2651_; lean_object* v___f_2652_; lean_object* v___f_2653_; lean_object* v___f_2654_; lean_object* v___x_2655_; lean_object* v___f_2656_; lean_object* v___f_2657_; lean_object* v___f_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; lean_object* v___x_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v_toCold_2666_; lean_object* v_cancelTk_x3f_2667_; 
v___x_2645_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1);
v_toApplicative_2646_ = lean_ctor_get(v___x_2645_, 0);
v_toFunctor_2647_ = lean_ctor_get(v_toApplicative_2646_, 0);
v_toSeq_2648_ = lean_ctor_get(v_toApplicative_2646_, 2);
v_toSeqLeft_2649_ = lean_ctor_get(v_toApplicative_2646_, 3);
v_toSeqRight_2650_ = lean_ctor_get(v_toApplicative_2646_, 4);
v___f_2651_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__2));
v___f_2652_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__3));
lean_inc_ref_n(v_toFunctor_2647_, 2);
v___f_2653_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2653_, 0, v_toFunctor_2647_);
v___f_2654_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2654_, 0, v_toFunctor_2647_);
v___x_2655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2655_, 0, v___f_2653_);
lean_ctor_set(v___x_2655_, 1, v___f_2654_);
lean_inc(v_toSeqRight_2650_);
v___f_2656_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2656_, 0, v_toSeqRight_2650_);
lean_inc(v_toSeqLeft_2649_);
v___f_2657_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2657_, 0, v_toSeqLeft_2649_);
lean_inc(v_toSeq_2648_);
v___f_2658_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2658_, 0, v_toSeq_2648_);
v___x_2659_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2659_, 0, v___x_2655_);
lean_ctor_set(v___x_2659_, 1, v___f_2651_);
lean_ctor_set(v___x_2659_, 2, v___f_2658_);
lean_ctor_set(v___x_2659_, 3, v___f_2657_);
lean_ctor_set(v___x_2659_, 4, v___f_2656_);
v___x_2660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2660_, 0, v___x_2659_);
lean_ctor_set(v___x_2660_, 1, v___f_2652_);
v___x_2661_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10);
v___x_2662_ = l_Lean_Core_instMonadRefCoreM;
v___x_2663_ = l_Lean_Core_instAddMessageContextCoreM;
v___x_2664_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___x_2663_, v___x_2660_);
v___x_2665_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2665_, 0, v___x_2661_);
lean_ctor_set(v___x_2665_, 1, v___x_2662_);
lean_ctor_set(v___x_2665_, 2, v___x_2664_);
v_toCold_2666_ = lean_ctor_get(v_a_2552_, 0);
v_cancelTk_x3f_2667_ = lean_ctor_get(v_toCold_2666_, 10);
if (lean_obj_tag(v_cancelTk_x3f_2667_) == 1)
{
lean_object* v_val_2668_; uint8_t v___x_2669_; 
v_val_2668_ = lean_ctor_get(v_cancelTk_x3f_2667_, 0);
v___x_2669_ = l_IO_CancelToken_isSet(v_val_2668_);
if (v___x_2669_ == 0)
{
lean_dec_ref_known(v___x_2665_, 3);
goto v___jp_2603_;
}
else
{
lean_object* v___x_4224__overap_2670_; lean_object* v___x_2671_; 
v___x_4224__overap_2670_ = l_Lean_throwInterruptException___redArg(v___x_2665_);
lean_inc(v_a_2553_);
lean_inc_ref(v_a_2552_);
v___x_2671_ = lean_apply_3(v___x_4224__overap_2670_, v_a_2552_, v_a_2553_, lean_box(0));
if (lean_obj_tag(v___x_2671_) == 0)
{
lean_dec_ref_known(v___x_2671_, 1);
goto v___jp_2603_;
}
else
{
lean_object* v_a_2672_; lean_object* v___x_2674_; uint8_t v_isShared_2675_; uint8_t v_isSharedCheck_2679_; 
lean_dec(v_a_2599_);
lean_dec_ref(v_inferType_2549_);
v_a_2672_ = lean_ctor_get(v___x_2671_, 0);
v_isSharedCheck_2679_ = !lean_is_exclusive(v___x_2671_);
if (v_isSharedCheck_2679_ == 0)
{
v___x_2674_ = v___x_2671_;
v_isShared_2675_ = v_isSharedCheck_2679_;
goto v_resetjp_2673_;
}
else
{
lean_inc(v_a_2672_);
lean_dec(v___x_2671_);
v___x_2674_ = lean_box(0);
v_isShared_2675_ = v_isSharedCheck_2679_;
goto v_resetjp_2673_;
}
v_resetjp_2673_:
{
lean_object* v___x_2677_; 
if (v_isShared_2675_ == 0)
{
v___x_2677_ = v___x_2674_;
goto v_reusejp_2676_;
}
else
{
lean_object* v_reuseFailAlloc_2678_; 
v_reuseFailAlloc_2678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2678_, 0, v_a_2672_);
v___x_2677_ = v_reuseFailAlloc_2678_;
goto v_reusejp_2676_;
}
v_reusejp_2676_:
{
return v___x_2677_;
}
}
}
}
}
else
{
lean_dec_ref_known(v___x_2665_, 3);
goto v___jp_2603_;
}
}
}
}
else
{
lean_object* v_a_2727_; lean_object* v___x_2729_; uint8_t v_isShared_2730_; uint8_t v_isSharedCheck_2734_; 
lean_dec_ref(v_inferType_2549_);
v_a_2727_ = lean_ctor_get(v___x_2598_, 0);
v_isSharedCheck_2734_ = !lean_is_exclusive(v___x_2598_);
if (v_isSharedCheck_2734_ == 0)
{
v___x_2729_ = v___x_2598_;
v_isShared_2730_ = v_isSharedCheck_2734_;
goto v_resetjp_2728_;
}
else
{
lean_inc(v_a_2727_);
lean_dec(v___x_2598_);
v___x_2729_ = lean_box(0);
v_isShared_2730_ = v_isSharedCheck_2734_;
goto v_resetjp_2728_;
}
v_resetjp_2728_:
{
lean_object* v___x_2732_; 
if (v_isShared_2730_ == 0)
{
v___x_2732_ = v___x_2729_;
goto v_reusejp_2731_;
}
else
{
lean_object* v_reuseFailAlloc_2733_; 
v_reuseFailAlloc_2733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2733_, 0, v_a_2727_);
v___x_2732_ = v_reuseFailAlloc_2733_;
goto v_reusejp_2731_;
}
v_reusejp_2731_:
{
return v___x_2732_;
}
}
}
}
else
{
lean_dec_ref(v_e_2548_);
goto v___jp_2555_;
}
}
v___jp_2555_:
{
lean_object* v___x_2556_; lean_object* v_toApplicative_2557_; lean_object* v_toFunctor_2558_; lean_object* v_toSeq_2559_; lean_object* v_toSeqLeft_2560_; lean_object* v_toSeqRight_2561_; lean_object* v___f_2562_; lean_object* v___f_2563_; lean_object* v___f_2564_; lean_object* v___f_2565_; lean_object* v___x_2566_; lean_object* v___f_2567_; lean_object* v___f_2568_; lean_object* v___f_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v_toCold_2577_; lean_object* v_cancelTk_x3f_2578_; 
v___x_2556_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1);
v_toApplicative_2557_ = lean_ctor_get(v___x_2556_, 0);
v_toFunctor_2558_ = lean_ctor_get(v_toApplicative_2557_, 0);
v_toSeq_2559_ = lean_ctor_get(v_toApplicative_2557_, 2);
v_toSeqLeft_2560_ = lean_ctor_get(v_toApplicative_2557_, 3);
v_toSeqRight_2561_ = lean_ctor_get(v_toApplicative_2557_, 4);
v___f_2562_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__2));
v___f_2563_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__3));
lean_inc_ref_n(v_toFunctor_2558_, 2);
v___f_2564_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2564_, 0, v_toFunctor_2558_);
v___f_2565_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2565_, 0, v_toFunctor_2558_);
v___x_2566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2566_, 0, v___f_2564_);
lean_ctor_set(v___x_2566_, 1, v___f_2565_);
lean_inc(v_toSeqRight_2561_);
v___f_2567_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2567_, 0, v_toSeqRight_2561_);
lean_inc(v_toSeqLeft_2560_);
v___f_2568_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2568_, 0, v_toSeqLeft_2560_);
lean_inc(v_toSeq_2559_);
v___f_2569_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2569_, 0, v_toSeq_2559_);
v___x_2570_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2570_, 0, v___x_2566_);
lean_ctor_set(v___x_2570_, 1, v___f_2562_);
lean_ctor_set(v___x_2570_, 2, v___f_2569_);
lean_ctor_set(v___x_2570_, 3, v___f_2568_);
lean_ctor_set(v___x_2570_, 4, v___f_2567_);
v___x_2571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2571_, 0, v___x_2570_);
lean_ctor_set(v___x_2571_, 1, v___f_2563_);
v___x_2572_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__10);
v___x_2573_ = l_Lean_Core_instMonadRefCoreM;
v___x_2574_ = l_Lean_Core_instAddMessageContextCoreM;
v___x_2575_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___x_2574_, v___x_2571_);
v___x_2576_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2576_, 0, v___x_2572_);
lean_ctor_set(v___x_2576_, 1, v___x_2573_);
lean_ctor_set(v___x_2576_, 2, v___x_2575_);
v_toCold_2577_ = lean_ctor_get(v_a_2552_, 0);
v_cancelTk_x3f_2578_ = lean_ctor_get(v_toCold_2577_, 10);
if (lean_obj_tag(v_cancelTk_x3f_2578_) == 1)
{
lean_object* v_val_2579_; uint8_t v___x_2580_; 
v_val_2579_ = lean_ctor_get(v_cancelTk_x3f_2578_, 0);
v___x_2580_ = l_IO_CancelToken_isSet(v_val_2579_);
if (v___x_2580_ == 0)
{
lean_object* v___x_2581_; 
lean_dec_ref_known(v___x_2576_, 3);
lean_inc(v_a_2553_);
lean_inc_ref(v_a_2552_);
lean_inc(v_a_2551_);
lean_inc_ref(v_a_2550_);
v___x_2581_ = lean_apply_5(v_inferType_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, lean_box(0));
return v___x_2581_;
}
else
{
lean_object* v___x_4199__overap_2582_; lean_object* v___x_2583_; 
v___x_4199__overap_2582_ = l_Lean_throwInterruptException___redArg(v___x_2576_);
lean_inc(v_a_2553_);
lean_inc_ref(v_a_2552_);
v___x_2583_ = lean_apply_3(v___x_4199__overap_2582_, v_a_2552_, v_a_2553_, lean_box(0));
if (lean_obj_tag(v___x_2583_) == 0)
{
lean_object* v___x_2584_; 
lean_dec_ref_known(v___x_2583_, 1);
lean_inc(v_a_2553_);
lean_inc_ref(v_a_2552_);
lean_inc(v_a_2551_);
lean_inc_ref(v_a_2550_);
v___x_2584_ = lean_apply_5(v_inferType_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, lean_box(0));
return v___x_2584_;
}
else
{
lean_object* v_a_2585_; lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2592_; 
lean_dec_ref(v_inferType_2549_);
v_a_2585_ = lean_ctor_get(v___x_2583_, 0);
v_isSharedCheck_2592_ = !lean_is_exclusive(v___x_2583_);
if (v_isSharedCheck_2592_ == 0)
{
v___x_2587_ = v___x_2583_;
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
else
{
lean_inc(v_a_2585_);
lean_dec(v___x_2583_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v___x_2590_; 
if (v_isShared_2588_ == 0)
{
v___x_2590_ = v___x_2587_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v_a_2585_);
v___x_2590_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2589_;
}
v_reusejp_2589_:
{
return v___x_2590_;
}
}
}
}
}
else
{
lean_object* v___x_2593_; 
lean_dec_ref_known(v___x_2576_, 3);
lean_inc(v_a_2553_);
lean_inc_ref(v_a_2552_);
lean_inc(v_a_2551_);
lean_inc_ref(v_a_2550_);
v___x_2593_ = lean_apply_5(v_inferType_2549_, v_a_2550_, v_a_2551_, v_a_2552_, v_a_2553_, lean_box(0));
return v___x_2593_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___boxed(lean_object* v_e_2735_, lean_object* v_inferType_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_){
_start:
{
lean_object* v_res_2742_; 
v_res_2742_ = l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache(v_e_2735_, v_inferType_2736_, v_a_2737_, v_a_2738_, v_a_2739_, v_a_2740_);
lean_dec(v_a_2740_);
lean_dec_ref(v_a_2739_);
lean_dec(v_a_2738_);
lean_dec_ref(v_a_2737_);
return v_res_2742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___redArg___lam__0(lean_object* v_x_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_){
_start:
{
lean_object* v___x_2796_; uint8_t v_beta_2797_; 
v___x_2796_ = l_Lean_Meta_Context_config(v___y_2744_);
v_beta_2797_ = lean_ctor_get_uint8(v___x_2796_, 13);
if (v_beta_2797_ == 0)
{
lean_dec_ref(v___x_2796_);
goto v___jp_2749_;
}
else
{
uint8_t v_iota_2798_; 
v_iota_2798_ = lean_ctor_get_uint8(v___x_2796_, 12);
if (v_iota_2798_ == 0)
{
lean_dec_ref(v___x_2796_);
goto v___jp_2749_;
}
else
{
uint8_t v_zeta_2799_; 
v_zeta_2799_ = lean_ctor_get_uint8(v___x_2796_, 15);
if (v_zeta_2799_ == 0)
{
lean_dec_ref(v___x_2796_);
goto v___jp_2749_;
}
else
{
uint8_t v_zetaHave_2800_; 
v_zetaHave_2800_ = lean_ctor_get_uint8(v___x_2796_, 18);
if (v_zetaHave_2800_ == 0)
{
lean_dec_ref(v___x_2796_);
goto v___jp_2749_;
}
else
{
uint8_t v_zetaDelta_2801_; 
v_zetaDelta_2801_ = lean_ctor_get_uint8(v___x_2796_, 16);
if (v_zetaDelta_2801_ == 0)
{
lean_dec_ref(v___x_2796_);
goto v___jp_2749_;
}
else
{
uint8_t v_etaStruct_2802_; uint8_t v_proj_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2806_; uint8_t v___x_2807_; 
v_etaStruct_2802_ = lean_ctor_get_uint8(v___x_2796_, 10);
v_proj_2803_ = lean_ctor_get_uint8(v___x_2796_, 14);
lean_dec_ref(v___x_2796_);
v___x_2804_ = lean_box(v_proj_2803_);
v___x_2805_ = lean_obj_tag_nat(v___x_2804_);
lean_dec(v___x_2804_);
v___x_2806_ = lean_unsigned_to_nat(2u);
v___x_2807_ = lean_nat_dec_eq(v___x_2805_, v___x_2806_);
if (v___x_2807_ == 0)
{
goto v___jp_2749_;
}
else
{
uint8_t v___x_2808_; uint8_t v___x_2809_; 
v___x_2808_ = 0;
v___x_2809_ = l_Lean_Meta_instBEqEtaStructMode_beq(v_etaStruct_2802_, v___x_2808_);
if (v___x_2809_ == 0)
{
goto v___jp_2749_;
}
else
{
lean_object* v___x_2810_; 
v___x_2810_ = lean_apply_5(v_x_2743_, v___y_2744_, v___y_2745_, v___y_2746_, v___y_2747_, lean_box(0));
return v___x_2810_;
}
}
}
}
}
}
}
v___jp_2749_:
{
lean_object* v___x_2750_; uint8_t v_foApprox_2751_; uint8_t v_ctxApprox_2752_; uint8_t v_quasiPatternApprox_2753_; uint8_t v_constApprox_2754_; uint8_t v_isDefEqStuckEx_2755_; uint8_t v_unificationHints_2756_; uint8_t v_proofIrrelevance_2757_; uint8_t v_assignSyntheticOpaque_2758_; uint8_t v_offsetCnstrs_2759_; uint8_t v_transparency_2760_; uint8_t v_univApprox_2761_; uint8_t v_zetaUnused_2762_; uint8_t v_canUnfoldPredicateConfig_2763_; uint8_t v_stringLitToCtor_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2795_; 
v___x_2750_ = l_Lean_Meta_Context_config(v___y_2744_);
v_foApprox_2751_ = lean_ctor_get_uint8(v___x_2750_, 0);
v_ctxApprox_2752_ = lean_ctor_get_uint8(v___x_2750_, 1);
v_quasiPatternApprox_2753_ = lean_ctor_get_uint8(v___x_2750_, 2);
v_constApprox_2754_ = lean_ctor_get_uint8(v___x_2750_, 3);
v_isDefEqStuckEx_2755_ = lean_ctor_get_uint8(v___x_2750_, 4);
v_unificationHints_2756_ = lean_ctor_get_uint8(v___x_2750_, 5);
v_proofIrrelevance_2757_ = lean_ctor_get_uint8(v___x_2750_, 6);
v_assignSyntheticOpaque_2758_ = lean_ctor_get_uint8(v___x_2750_, 7);
v_offsetCnstrs_2759_ = lean_ctor_get_uint8(v___x_2750_, 8);
v_transparency_2760_ = lean_ctor_get_uint8(v___x_2750_, 9);
v_univApprox_2761_ = lean_ctor_get_uint8(v___x_2750_, 11);
v_zetaUnused_2762_ = lean_ctor_get_uint8(v___x_2750_, 17);
v_canUnfoldPredicateConfig_2763_ = lean_ctor_get_uint8(v___x_2750_, 19);
v_stringLitToCtor_2764_ = lean_ctor_get_uint8(v___x_2750_, 20);
v_isSharedCheck_2795_ = !lean_is_exclusive(v___x_2750_);
if (v_isSharedCheck_2795_ == 0)
{
v___x_2766_ = v___x_2750_;
v_isShared_2767_ = v_isSharedCheck_2795_;
goto v_resetjp_2765_;
}
else
{
lean_dec(v___x_2750_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2795_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
uint8_t v___x_2768_; uint8_t v___x_2769_; uint8_t v___x_2770_; lean_object* v___x_2772_; 
v___x_2768_ = 1;
v___x_2769_ = 0;
v___x_2770_ = 2;
if (v_isShared_2767_ == 0)
{
v___x_2772_ = v___x_2766_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2794_; 
v_reuseFailAlloc_2794_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 0, v_foApprox_2751_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 1, v_ctxApprox_2752_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 2, v_quasiPatternApprox_2753_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 3, v_constApprox_2754_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 4, v_isDefEqStuckEx_2755_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 5, v_unificationHints_2756_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 6, v_proofIrrelevance_2757_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 7, v_assignSyntheticOpaque_2758_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 8, v_offsetCnstrs_2759_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 9, v_transparency_2760_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 11, v_univApprox_2761_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 17, v_zetaUnused_2762_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 19, v_canUnfoldPredicateConfig_2763_);
lean_ctor_set_uint8(v_reuseFailAlloc_2794_, 20, v_stringLitToCtor_2764_);
v___x_2772_ = v_reuseFailAlloc_2794_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
uint8_t v_trackZetaDelta_2773_; lean_object* v_zetaDeltaSet_2774_; lean_object* v_lctx_2775_; lean_object* v_localInstances_2776_; lean_object* v_defEqCtx_x3f_2777_; lean_object* v_synthPendingDepth_2778_; lean_object* v_customCanUnfoldPredicate_x3f_2779_; uint8_t v_univApprox_2780_; uint8_t v_inTypeClassResolution_2781_; uint8_t v_cacheInferType_2782_; lean_object* v___x_2784_; uint8_t v_isShared_2785_; uint8_t v_isSharedCheck_2792_; 
lean_ctor_set_uint8(v___x_2772_, 10, v___x_2769_);
lean_ctor_set_uint8(v___x_2772_, 12, v___x_2768_);
lean_ctor_set_uint8(v___x_2772_, 13, v___x_2768_);
lean_ctor_set_uint8(v___x_2772_, 14, v___x_2770_);
lean_ctor_set_uint8(v___x_2772_, 15, v___x_2768_);
lean_ctor_set_uint8(v___x_2772_, 16, v___x_2768_);
lean_ctor_set_uint8(v___x_2772_, 18, v___x_2768_);
v_trackZetaDelta_2773_ = lean_ctor_get_uint8(v___y_2744_, sizeof(void*)*7);
v_zetaDeltaSet_2774_ = lean_ctor_get(v___y_2744_, 1);
v_lctx_2775_ = lean_ctor_get(v___y_2744_, 2);
v_localInstances_2776_ = lean_ctor_get(v___y_2744_, 3);
v_defEqCtx_x3f_2777_ = lean_ctor_get(v___y_2744_, 4);
v_synthPendingDepth_2778_ = lean_ctor_get(v___y_2744_, 5);
v_customCanUnfoldPredicate_x3f_2779_ = lean_ctor_get(v___y_2744_, 6);
v_univApprox_2780_ = lean_ctor_get_uint8(v___y_2744_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2781_ = lean_ctor_get_uint8(v___y_2744_, sizeof(void*)*7 + 2);
v_cacheInferType_2782_ = lean_ctor_get_uint8(v___y_2744_, sizeof(void*)*7 + 3);
v_isSharedCheck_2792_ = !lean_is_exclusive(v___y_2744_);
if (v_isSharedCheck_2792_ == 0)
{
lean_object* v_unused_2793_; 
v_unused_2793_ = lean_ctor_get(v___y_2744_, 0);
lean_dec(v_unused_2793_);
v___x_2784_ = v___y_2744_;
v_isShared_2785_ = v_isSharedCheck_2792_;
goto v_resetjp_2783_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_2779_);
lean_inc(v_synthPendingDepth_2778_);
lean_inc(v_defEqCtx_x3f_2777_);
lean_inc(v_localInstances_2776_);
lean_inc(v_lctx_2775_);
lean_inc(v_zetaDeltaSet_2774_);
lean_dec(v___y_2744_);
v___x_2784_ = lean_box(0);
v_isShared_2785_ = v_isSharedCheck_2792_;
goto v_resetjp_2783_;
}
v_resetjp_2783_:
{
uint64_t v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2789_; 
v___x_2786_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_2772_);
v___x_2787_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2787_, 0, v___x_2772_);
lean_ctor_set_uint64(v___x_2787_, sizeof(void*)*1, v___x_2786_);
if (v_isShared_2785_ == 0)
{
lean_ctor_set(v___x_2784_, 0, v___x_2787_);
v___x_2789_ = v___x_2784_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2791_; 
v_reuseFailAlloc_2791_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_2791_, 0, v___x_2787_);
lean_ctor_set(v_reuseFailAlloc_2791_, 1, v_zetaDeltaSet_2774_);
lean_ctor_set(v_reuseFailAlloc_2791_, 2, v_lctx_2775_);
lean_ctor_set(v_reuseFailAlloc_2791_, 3, v_localInstances_2776_);
lean_ctor_set(v_reuseFailAlloc_2791_, 4, v_defEqCtx_x3f_2777_);
lean_ctor_set(v_reuseFailAlloc_2791_, 5, v_synthPendingDepth_2778_);
lean_ctor_set(v_reuseFailAlloc_2791_, 6, v_customCanUnfoldPredicate_x3f_2779_);
lean_ctor_set_uint8(v_reuseFailAlloc_2791_, sizeof(void*)*7, v_trackZetaDelta_2773_);
lean_ctor_set_uint8(v_reuseFailAlloc_2791_, sizeof(void*)*7 + 1, v_univApprox_2780_);
lean_ctor_set_uint8(v_reuseFailAlloc_2791_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2781_);
lean_ctor_set_uint8(v_reuseFailAlloc_2791_, sizeof(void*)*7 + 3, v_cacheInferType_2782_);
v___x_2789_ = v_reuseFailAlloc_2791_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
lean_object* v___x_2790_; 
v___x_2790_ = lean_apply_5(v_x_2743_, v___x_2789_, v___y_2745_, v___y_2746_, v___y_2747_, lean_box(0));
return v___x_2790_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___redArg___lam__0___boxed(lean_object* v_x_2811_, lean_object* v___y_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_){
_start:
{
lean_object* v_res_2817_; 
v_res_2817_ = l_Lean_Meta_withInferTypeConfig___redArg___lam__0(v_x_2811_, v___y_2812_, v___y_2813_, v___y_2814_, v___y_2815_);
return v_res_2817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___redArg(lean_object* v_x_2818_, lean_object* v_a_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_){
_start:
{
lean_object* v___y_2825_; lean_object* v___x_2842_; uint8_t v_transparency_2843_; uint8_t v___x_2844_; uint8_t v___x_2845_; 
v___x_2842_ = l_Lean_Meta_Context_config(v_a_2819_);
v_transparency_2843_ = lean_ctor_get_uint8(v___x_2842_, 9);
lean_dec_ref(v___x_2842_);
v___x_2844_ = 1;
v___x_2845_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_2843_, v___x_2844_);
if (v___x_2845_ == 0)
{
lean_object* v___x_2846_; 
lean_inc(v_a_2822_);
lean_inc_ref(v_a_2821_);
lean_inc(v_a_2820_);
lean_inc_ref(v_a_2819_);
v___x_2846_ = l_Lean_Meta_withInferTypeConfig___redArg___lam__0(v_x_2818_, v_a_2819_, v_a_2820_, v_a_2821_, v_a_2822_);
v___y_2825_ = v___x_2846_;
goto v___jp_2824_;
}
else
{
lean_object* v_keyedConfig_2847_; uint8_t v_trackZetaDelta_2848_; lean_object* v_zetaDeltaSet_2849_; lean_object* v_lctx_2850_; lean_object* v_localInstances_2851_; lean_object* v_defEqCtx_x3f_2852_; lean_object* v_synthPendingDepth_2853_; lean_object* v_customCanUnfoldPredicate_x3f_2854_; uint8_t v_univApprox_2855_; uint8_t v_inTypeClassResolution_2856_; uint8_t v_cacheInferType_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; 
v_keyedConfig_2847_ = lean_ctor_get(v_a_2819_, 0);
v_trackZetaDelta_2848_ = lean_ctor_get_uint8(v_a_2819_, sizeof(void*)*7);
v_zetaDeltaSet_2849_ = lean_ctor_get(v_a_2819_, 1);
v_lctx_2850_ = lean_ctor_get(v_a_2819_, 2);
v_localInstances_2851_ = lean_ctor_get(v_a_2819_, 3);
v_defEqCtx_x3f_2852_ = lean_ctor_get(v_a_2819_, 4);
v_synthPendingDepth_2853_ = lean_ctor_get(v_a_2819_, 5);
v_customCanUnfoldPredicate_x3f_2854_ = lean_ctor_get(v_a_2819_, 6);
v_univApprox_2855_ = lean_ctor_get_uint8(v_a_2819_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2856_ = lean_ctor_get_uint8(v_a_2819_, sizeof(void*)*7 + 2);
v_cacheInferType_2857_ = lean_ctor_get_uint8(v_a_2819_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2847_);
v___x_2858_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2844_, v_keyedConfig_2847_);
lean_inc(v_customCanUnfoldPredicate_x3f_2854_);
lean_inc(v_synthPendingDepth_2853_);
lean_inc(v_defEqCtx_x3f_2852_);
lean_inc_ref(v_localInstances_2851_);
lean_inc_ref(v_lctx_2850_);
lean_inc(v_zetaDeltaSet_2849_);
v___x_2859_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2859_, 0, v___x_2858_);
lean_ctor_set(v___x_2859_, 1, v_zetaDeltaSet_2849_);
lean_ctor_set(v___x_2859_, 2, v_lctx_2850_);
lean_ctor_set(v___x_2859_, 3, v_localInstances_2851_);
lean_ctor_set(v___x_2859_, 4, v_defEqCtx_x3f_2852_);
lean_ctor_set(v___x_2859_, 5, v_synthPendingDepth_2853_);
lean_ctor_set(v___x_2859_, 6, v_customCanUnfoldPredicate_x3f_2854_);
lean_ctor_set_uint8(v___x_2859_, sizeof(void*)*7, v_trackZetaDelta_2848_);
lean_ctor_set_uint8(v___x_2859_, sizeof(void*)*7 + 1, v_univApprox_2855_);
lean_ctor_set_uint8(v___x_2859_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2856_);
lean_ctor_set_uint8(v___x_2859_, sizeof(void*)*7 + 3, v_cacheInferType_2857_);
lean_inc(v_a_2822_);
lean_inc_ref(v_a_2821_);
lean_inc(v_a_2820_);
v___x_2860_ = l_Lean_Meta_withInferTypeConfig___redArg___lam__0(v_x_2818_, v___x_2859_, v_a_2820_, v_a_2821_, v_a_2822_);
v___y_2825_ = v___x_2860_;
goto v___jp_2824_;
}
v___jp_2824_:
{
if (lean_obj_tag(v___y_2825_) == 0)
{
lean_object* v_a_2826_; lean_object* v___x_2828_; uint8_t v_isShared_2829_; uint8_t v_isSharedCheck_2833_; 
v_a_2826_ = lean_ctor_get(v___y_2825_, 0);
v_isSharedCheck_2833_ = !lean_is_exclusive(v___y_2825_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2828_ = v___y_2825_;
v_isShared_2829_ = v_isSharedCheck_2833_;
goto v_resetjp_2827_;
}
else
{
lean_inc(v_a_2826_);
lean_dec(v___y_2825_);
v___x_2828_ = lean_box(0);
v_isShared_2829_ = v_isSharedCheck_2833_;
goto v_resetjp_2827_;
}
v_resetjp_2827_:
{
lean_object* v___x_2831_; 
if (v_isShared_2829_ == 0)
{
v___x_2831_ = v___x_2828_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2832_; 
v_reuseFailAlloc_2832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2832_, 0, v_a_2826_);
v___x_2831_ = v_reuseFailAlloc_2832_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
return v___x_2831_;
}
}
}
else
{
lean_object* v_a_2834_; lean_object* v___x_2836_; uint8_t v_isShared_2837_; uint8_t v_isSharedCheck_2841_; 
v_a_2834_ = lean_ctor_get(v___y_2825_, 0);
v_isSharedCheck_2841_ = !lean_is_exclusive(v___y_2825_);
if (v_isSharedCheck_2841_ == 0)
{
v___x_2836_ = v___y_2825_;
v_isShared_2837_ = v_isSharedCheck_2841_;
goto v_resetjp_2835_;
}
else
{
lean_inc(v_a_2834_);
lean_dec(v___y_2825_);
v___x_2836_ = lean_box(0);
v_isShared_2837_ = v_isSharedCheck_2841_;
goto v_resetjp_2835_;
}
v_resetjp_2835_:
{
lean_object* v___x_2839_; 
if (v_isShared_2837_ == 0)
{
v___x_2839_ = v___x_2836_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v_a_2834_);
v___x_2839_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
return v___x_2839_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___redArg___boxed(lean_object* v_x_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_){
_start:
{
lean_object* v_res_2867_; 
v_res_2867_ = l_Lean_Meta_withInferTypeConfig___redArg(v_x_2861_, v_a_2862_, v_a_2863_, v_a_2864_, v_a_2865_);
lean_dec(v_a_2865_);
lean_dec_ref(v_a_2864_);
lean_dec(v_a_2863_);
lean_dec_ref(v_a_2862_);
return v_res_2867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig(lean_object* v_00_u03b1_2868_, lean_object* v_x_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_){
_start:
{
lean_object* v___y_2876_; lean_object* v___x_2893_; uint8_t v_transparency_2894_; uint8_t v___x_2895_; uint8_t v___x_2896_; 
v___x_2893_ = l_Lean_Meta_Context_config(v_a_2870_);
v_transparency_2894_ = lean_ctor_get_uint8(v___x_2893_, 9);
lean_dec_ref(v___x_2893_);
v___x_2895_ = 1;
v___x_2896_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_2894_, v___x_2895_);
if (v___x_2896_ == 0)
{
lean_object* v___x_2897_; 
lean_inc(v_a_2873_);
lean_inc_ref(v_a_2872_);
lean_inc(v_a_2871_);
lean_inc_ref(v_a_2870_);
v___x_2897_ = l_Lean_Meta_withInferTypeConfig___redArg___lam__0(v_x_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2876_ = v___x_2897_;
goto v___jp_2875_;
}
else
{
lean_object* v_keyedConfig_2898_; uint8_t v_trackZetaDelta_2899_; lean_object* v_zetaDeltaSet_2900_; lean_object* v_lctx_2901_; lean_object* v_localInstances_2902_; lean_object* v_defEqCtx_x3f_2903_; lean_object* v_synthPendingDepth_2904_; lean_object* v_customCanUnfoldPredicate_x3f_2905_; uint8_t v_univApprox_2906_; uint8_t v_inTypeClassResolution_2907_; uint8_t v_cacheInferType_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; 
v_keyedConfig_2898_ = lean_ctor_get(v_a_2870_, 0);
v_trackZetaDelta_2899_ = lean_ctor_get_uint8(v_a_2870_, sizeof(void*)*7);
v_zetaDeltaSet_2900_ = lean_ctor_get(v_a_2870_, 1);
v_lctx_2901_ = lean_ctor_get(v_a_2870_, 2);
v_localInstances_2902_ = lean_ctor_get(v_a_2870_, 3);
v_defEqCtx_x3f_2903_ = lean_ctor_get(v_a_2870_, 4);
v_synthPendingDepth_2904_ = lean_ctor_get(v_a_2870_, 5);
v_customCanUnfoldPredicate_x3f_2905_ = lean_ctor_get(v_a_2870_, 6);
v_univApprox_2906_ = lean_ctor_get_uint8(v_a_2870_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2907_ = lean_ctor_get_uint8(v_a_2870_, sizeof(void*)*7 + 2);
v_cacheInferType_2908_ = lean_ctor_get_uint8(v_a_2870_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2898_);
v___x_2909_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2895_, v_keyedConfig_2898_);
lean_inc(v_customCanUnfoldPredicate_x3f_2905_);
lean_inc(v_synthPendingDepth_2904_);
lean_inc(v_defEqCtx_x3f_2903_);
lean_inc_ref(v_localInstances_2902_);
lean_inc_ref(v_lctx_2901_);
lean_inc(v_zetaDeltaSet_2900_);
v___x_2910_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2910_, 0, v___x_2909_);
lean_ctor_set(v___x_2910_, 1, v_zetaDeltaSet_2900_);
lean_ctor_set(v___x_2910_, 2, v_lctx_2901_);
lean_ctor_set(v___x_2910_, 3, v_localInstances_2902_);
lean_ctor_set(v___x_2910_, 4, v_defEqCtx_x3f_2903_);
lean_ctor_set(v___x_2910_, 5, v_synthPendingDepth_2904_);
lean_ctor_set(v___x_2910_, 6, v_customCanUnfoldPredicate_x3f_2905_);
lean_ctor_set_uint8(v___x_2910_, sizeof(void*)*7, v_trackZetaDelta_2899_);
lean_ctor_set_uint8(v___x_2910_, sizeof(void*)*7 + 1, v_univApprox_2906_);
lean_ctor_set_uint8(v___x_2910_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2907_);
lean_ctor_set_uint8(v___x_2910_, sizeof(void*)*7 + 3, v_cacheInferType_2908_);
lean_inc(v_a_2873_);
lean_inc_ref(v_a_2872_);
lean_inc(v_a_2871_);
v___x_2911_ = l_Lean_Meta_withInferTypeConfig___redArg___lam__0(v_x_2869_, v___x_2910_, v_a_2871_, v_a_2872_, v_a_2873_);
v___y_2876_ = v___x_2911_;
goto v___jp_2875_;
}
v___jp_2875_:
{
if (lean_obj_tag(v___y_2876_) == 0)
{
lean_object* v_a_2877_; lean_object* v___x_2879_; uint8_t v_isShared_2880_; uint8_t v_isSharedCheck_2884_; 
v_a_2877_ = lean_ctor_get(v___y_2876_, 0);
v_isSharedCheck_2884_ = !lean_is_exclusive(v___y_2876_);
if (v_isSharedCheck_2884_ == 0)
{
v___x_2879_ = v___y_2876_;
v_isShared_2880_ = v_isSharedCheck_2884_;
goto v_resetjp_2878_;
}
else
{
lean_inc(v_a_2877_);
lean_dec(v___y_2876_);
v___x_2879_ = lean_box(0);
v_isShared_2880_ = v_isSharedCheck_2884_;
goto v_resetjp_2878_;
}
v_resetjp_2878_:
{
lean_object* v___x_2882_; 
if (v_isShared_2880_ == 0)
{
v___x_2882_ = v___x_2879_;
goto v_reusejp_2881_;
}
else
{
lean_object* v_reuseFailAlloc_2883_; 
v_reuseFailAlloc_2883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2883_, 0, v_a_2877_);
v___x_2882_ = v_reuseFailAlloc_2883_;
goto v_reusejp_2881_;
}
v_reusejp_2881_:
{
return v___x_2882_;
}
}
}
else
{
lean_object* v_a_2885_; lean_object* v___x_2887_; uint8_t v_isShared_2888_; uint8_t v_isSharedCheck_2892_; 
v_a_2885_ = lean_ctor_get(v___y_2876_, 0);
v_isSharedCheck_2892_ = !lean_is_exclusive(v___y_2876_);
if (v_isSharedCheck_2892_ == 0)
{
v___x_2887_ = v___y_2876_;
v_isShared_2888_ = v_isSharedCheck_2892_;
goto v_resetjp_2886_;
}
else
{
lean_inc(v_a_2885_);
lean_dec(v___y_2876_);
v___x_2887_ = lean_box(0);
v_isShared_2888_ = v_isSharedCheck_2892_;
goto v_resetjp_2886_;
}
v_resetjp_2886_:
{
lean_object* v___x_2890_; 
if (v_isShared_2888_ == 0)
{
v___x_2890_ = v___x_2887_;
goto v_reusejp_2889_;
}
else
{
lean_object* v_reuseFailAlloc_2891_; 
v_reuseFailAlloc_2891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2891_, 0, v_a_2885_);
v___x_2890_ = v_reuseFailAlloc_2891_;
goto v_reusejp_2889_;
}
v_reusejp_2889_:
{
return v___x_2890_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withInferTypeConfig___boxed(lean_object* v_00_u03b1_2912_, lean_object* v_x_2913_, lean_object* v_a_2914_, lean_object* v_a_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_, lean_object* v_a_2918_){
_start:
{
lean_object* v_res_2919_; 
v_res_2919_ = l_Lean_Meta_withInferTypeConfig(v_00_u03b1_2912_, v_x_2913_, v_a_2914_, v_a_2915_, v_a_2916_, v_a_2917_);
lean_dec(v_a_2917_);
lean_dec_ref(v_a_2916_);
lean_dec(v_a_2915_);
lean_dec_ref(v_a_2914_);
return v_res_2919_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; 
v___x_2920_ = lean_box(0);
v___x_2921_ = l_Lean_interruptExceptionId;
v___x_2922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2922_, 0, v___x_2921_);
lean_ctor_set(v___x_2922_, 1, v___x_2920_);
return v___x_2922_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg(){
_start:
{
lean_object* v___x_2924_; lean_object* v___x_2925_; 
v___x_2924_ = lean_obj_once(&l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg___closed__0, &l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg___closed__0);
v___x_2925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2925_, 0, v___x_2924_);
return v___x_2925_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg___boxed(lean_object* v___y_2926_){
_start:
{
lean_object* v_res_2927_; 
v_res_2927_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0(lean_object* v_00_u03b1_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_){
_start:
{
lean_object* v___x_2932_; 
v___x_2932_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
return v___x_2932_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___boxed(lean_object* v_00_u03b1_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_){
_start:
{
lean_object* v_res_2937_; 
v_res_2937_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0(v_00_u03b1_2933_, v___y_2934_, v___y_2935_);
lean_dec(v___y_2935_);
lean_dec_ref(v___y_2934_);
return v_res_2937_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2_spec__5___redArg(lean_object* v_x_2938_, lean_object* v_x_2939_, lean_object* v_x_2940_, lean_object* v_x_2941_){
_start:
{
lean_object* v_ks_2942_; lean_object* v_vs_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_2975_; 
v_ks_2942_ = lean_ctor_get(v_x_2938_, 0);
v_vs_2943_ = lean_ctor_get(v_x_2938_, 1);
v_isSharedCheck_2975_ = !lean_is_exclusive(v_x_2938_);
if (v_isSharedCheck_2975_ == 0)
{
v___x_2945_ = v_x_2938_;
v_isShared_2946_ = v_isSharedCheck_2975_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_vs_2943_);
lean_inc(v_ks_2942_);
lean_dec(v_x_2938_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_2975_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v___x_2947_; uint8_t v___x_2948_; 
v___x_2947_ = lean_array_get_size(v_ks_2942_);
v___x_2948_ = lean_nat_dec_lt(v_x_2939_, v___x_2947_);
if (v___x_2948_ == 0)
{
lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2952_; 
lean_dec(v_x_2939_);
v___x_2949_ = lean_array_push(v_ks_2942_, v_x_2940_);
v___x_2950_ = lean_array_push(v_vs_2943_, v_x_2941_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 1, v___x_2950_);
lean_ctor_set(v___x_2945_, 0, v___x_2949_);
v___x_2952_ = v___x_2945_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2953_; 
v_reuseFailAlloc_2953_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2953_, 0, v___x_2949_);
lean_ctor_set(v_reuseFailAlloc_2953_, 1, v___x_2950_);
v___x_2952_ = v_reuseFailAlloc_2953_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
return v___x_2952_;
}
}
else
{
lean_object* v_expr_2954_; uint64_t v_configKey_2955_; lean_object* v_k_x27_2956_; lean_object* v_expr_2957_; uint64_t v_configKey_2958_; uint64_t v___x_2959_; uint64_t v___x_2960_; uint64_t v___x_2961_; uint64_t v___x_2962_; uint8_t v___x_2963_; 
v_expr_2954_ = lean_ctor_get(v_x_2940_, 0);
v_configKey_2955_ = lean_ctor_get_uint64(v_x_2940_, sizeof(void*)*1);
v_k_x27_2956_ = lean_array_fget_borrowed(v_ks_2942_, v_x_2939_);
v_expr_2957_ = lean_ctor_get(v_k_x27_2956_, 0);
v_configKey_2958_ = lean_ctor_get_uint64(v_k_x27_2956_, sizeof(void*)*1);
v___x_2959_ = l_Lean_Expr_hash(v_expr_2954_);
v___x_2960_ = lean_uint64_mix_hash(v___x_2959_, v_configKey_2955_);
v___x_2961_ = l_Lean_Expr_hash(v_expr_2957_);
v___x_2962_ = lean_uint64_mix_hash(v___x_2961_, v_configKey_2958_);
v___x_2963_ = lean_uint64_dec_eq(v___x_2960_, v___x_2962_);
if (v___x_2963_ == 0)
{
lean_object* v___x_2965_; 
if (v_isShared_2946_ == 0)
{
v___x_2965_ = v___x_2945_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2969_; 
v_reuseFailAlloc_2969_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2969_, 0, v_ks_2942_);
lean_ctor_set(v_reuseFailAlloc_2969_, 1, v_vs_2943_);
v___x_2965_ = v_reuseFailAlloc_2969_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
lean_object* v___x_2966_; lean_object* v___x_2967_; 
v___x_2966_ = lean_unsigned_to_nat(1u);
v___x_2967_ = lean_nat_add(v_x_2939_, v___x_2966_);
lean_dec(v_x_2939_);
v_x_2938_ = v___x_2965_;
v_x_2939_ = v___x_2967_;
goto _start;
}
}
else
{
lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___x_2973_; 
v___x_2970_ = lean_array_fset(v_ks_2942_, v_x_2939_, v_x_2940_);
v___x_2971_ = lean_array_fset(v_vs_2943_, v_x_2939_, v_x_2941_);
lean_dec(v_x_2939_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 1, v___x_2971_);
lean_ctor_set(v___x_2945_, 0, v___x_2970_);
v___x_2973_ = v___x_2945_;
goto v_reusejp_2972_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v___x_2970_);
lean_ctor_set(v_reuseFailAlloc_2974_, 1, v___x_2971_);
v___x_2973_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2972_;
}
v_reusejp_2972_:
{
return v___x_2973_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2___redArg(lean_object* v_n_2976_, lean_object* v_k_2977_, lean_object* v_v_2978_){
_start:
{
lean_object* v___x_2979_; lean_object* v___x_2980_; 
v___x_2979_ = lean_unsigned_to_nat(0u);
v___x_2980_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2_spec__5___redArg(v_n_2976_, v___x_2979_, v_k_2977_, v_v_2978_);
return v___x_2980_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg(lean_object* v_x_2981_, size_t v_x_2982_, size_t v_x_2983_, lean_object* v_x_2984_, lean_object* v_x_2985_){
_start:
{
if (lean_obj_tag(v_x_2981_) == 0)
{
lean_object* v_es_2986_; size_t v___x_2987_; size_t v___x_2988_; lean_object* v_j_2989_; lean_object* v___x_2990_; uint8_t v___x_2991_; 
v_es_2986_ = lean_ctor_get(v_x_2981_, 0);
v___x_2987_ = ((size_t)31ULL);
v___x_2988_ = lean_usize_land(v_x_2982_, v___x_2987_);
v_j_2989_ = lean_usize_to_nat(v___x_2988_);
v___x_2990_ = lean_array_get_size(v_es_2986_);
v___x_2991_ = lean_nat_dec_lt(v_j_2989_, v___x_2990_);
if (v___x_2991_ == 0)
{
lean_dec(v_j_2989_);
lean_dec(v_x_2985_);
lean_dec_ref(v_x_2984_);
return v_x_2981_;
}
else
{
lean_object* v___x_2993_; uint8_t v_isShared_2994_; uint8_t v_isSharedCheck_3038_; 
lean_inc_ref(v_es_2986_);
v_isSharedCheck_3038_ = !lean_is_exclusive(v_x_2981_);
if (v_isSharedCheck_3038_ == 0)
{
lean_object* v_unused_3039_; 
v_unused_3039_ = lean_ctor_get(v_x_2981_, 0);
lean_dec(v_unused_3039_);
v___x_2993_ = v_x_2981_;
v_isShared_2994_ = v_isSharedCheck_3038_;
goto v_resetjp_2992_;
}
else
{
lean_dec(v_x_2981_);
v___x_2993_ = lean_box(0);
v_isShared_2994_ = v_isSharedCheck_3038_;
goto v_resetjp_2992_;
}
v_resetjp_2992_:
{
lean_object* v_v_2995_; lean_object* v___x_2996_; lean_object* v_xs_x27_2997_; lean_object* v___y_2999_; 
v_v_2995_ = lean_array_fget(v_es_2986_, v_j_2989_);
v___x_2996_ = lean_box(0);
v_xs_x27_2997_ = lean_array_fset(v_es_2986_, v_j_2989_, v___x_2996_);
switch(lean_obj_tag(v_v_2995_))
{
case 0:
{
lean_object* v_key_3004_; lean_object* v_val_3005_; lean_object* v___x_3007_; uint8_t v_isShared_3008_; uint8_t v_isSharedCheck_3023_; 
v_key_3004_ = lean_ctor_get(v_v_2995_, 0);
v_val_3005_ = lean_ctor_get(v_v_2995_, 1);
v_isSharedCheck_3023_ = !lean_is_exclusive(v_v_2995_);
if (v_isSharedCheck_3023_ == 0)
{
v___x_3007_ = v_v_2995_;
v_isShared_3008_ = v_isSharedCheck_3023_;
goto v_resetjp_3006_;
}
else
{
lean_inc(v_val_3005_);
lean_inc(v_key_3004_);
lean_dec(v_v_2995_);
v___x_3007_ = lean_box(0);
v_isShared_3008_ = v_isSharedCheck_3023_;
goto v_resetjp_3006_;
}
v_resetjp_3006_:
{
lean_object* v_expr_3009_; uint64_t v_configKey_3010_; lean_object* v_expr_3011_; uint64_t v_configKey_3012_; uint64_t v___x_3013_; uint64_t v___x_3014_; uint64_t v___x_3015_; uint64_t v___x_3016_; uint8_t v___x_3017_; 
v_expr_3009_ = lean_ctor_get(v_x_2984_, 0);
v_configKey_3010_ = lean_ctor_get_uint64(v_x_2984_, sizeof(void*)*1);
v_expr_3011_ = lean_ctor_get(v_key_3004_, 0);
v_configKey_3012_ = lean_ctor_get_uint64(v_key_3004_, sizeof(void*)*1);
v___x_3013_ = l_Lean_Expr_hash(v_expr_3009_);
v___x_3014_ = lean_uint64_mix_hash(v___x_3013_, v_configKey_3010_);
v___x_3015_ = l_Lean_Expr_hash(v_expr_3011_);
v___x_3016_ = lean_uint64_mix_hash(v___x_3015_, v_configKey_3012_);
v___x_3017_ = lean_uint64_dec_eq(v___x_3014_, v___x_3016_);
if (v___x_3017_ == 0)
{
lean_object* v___x_3018_; lean_object* v___x_3019_; 
lean_del_object(v___x_3007_);
v___x_3018_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_3004_, v_val_3005_, v_x_2984_, v_x_2985_);
v___x_3019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3019_, 0, v___x_3018_);
v___y_2999_ = v___x_3019_;
goto v___jp_2998_;
}
else
{
lean_object* v___x_3021_; 
lean_dec(v_val_3005_);
lean_dec(v_key_3004_);
if (v_isShared_3008_ == 0)
{
lean_ctor_set(v___x_3007_, 1, v_x_2985_);
lean_ctor_set(v___x_3007_, 0, v_x_2984_);
v___x_3021_ = v___x_3007_;
goto v_reusejp_3020_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_x_2984_);
lean_ctor_set(v_reuseFailAlloc_3022_, 1, v_x_2985_);
v___x_3021_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3020_;
}
v_reusejp_3020_:
{
v___y_2999_ = v___x_3021_;
goto v___jp_2998_;
}
}
}
}
case 1:
{
lean_object* v_node_3024_; lean_object* v___x_3026_; uint8_t v_isShared_3027_; uint8_t v_isSharedCheck_3036_; 
v_node_3024_ = lean_ctor_get(v_v_2995_, 0);
v_isSharedCheck_3036_ = !lean_is_exclusive(v_v_2995_);
if (v_isSharedCheck_3036_ == 0)
{
v___x_3026_ = v_v_2995_;
v_isShared_3027_ = v_isSharedCheck_3036_;
goto v_resetjp_3025_;
}
else
{
lean_inc(v_node_3024_);
lean_dec(v_v_2995_);
v___x_3026_ = lean_box(0);
v_isShared_3027_ = v_isSharedCheck_3036_;
goto v_resetjp_3025_;
}
v_resetjp_3025_:
{
size_t v___x_3028_; size_t v___x_3029_; size_t v___x_3030_; size_t v___x_3031_; lean_object* v___x_3032_; lean_object* v___x_3034_; 
v___x_3028_ = ((size_t)5ULL);
v___x_3029_ = lean_usize_shift_right(v_x_2982_, v___x_3028_);
v___x_3030_ = ((size_t)1ULL);
v___x_3031_ = lean_usize_add(v_x_2983_, v___x_3030_);
v___x_3032_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg(v_node_3024_, v___x_3029_, v___x_3031_, v_x_2984_, v_x_2985_);
if (v_isShared_3027_ == 0)
{
lean_ctor_set(v___x_3026_, 0, v___x_3032_);
v___x_3034_ = v___x_3026_;
goto v_reusejp_3033_;
}
else
{
lean_object* v_reuseFailAlloc_3035_; 
v_reuseFailAlloc_3035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3035_, 0, v___x_3032_);
v___x_3034_ = v_reuseFailAlloc_3035_;
goto v_reusejp_3033_;
}
v_reusejp_3033_:
{
v___y_2999_ = v___x_3034_;
goto v___jp_2998_;
}
}
}
default: 
{
lean_object* v___x_3037_; 
v___x_3037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3037_, 0, v_x_2984_);
lean_ctor_set(v___x_3037_, 1, v_x_2985_);
v___y_2999_ = v___x_3037_;
goto v___jp_2998_;
}
}
v___jp_2998_:
{
lean_object* v___x_3000_; lean_object* v___x_3002_; 
v___x_3000_ = lean_array_fset(v_xs_x27_2997_, v_j_2989_, v___y_2999_);
lean_dec(v_j_2989_);
if (v_isShared_2994_ == 0)
{
lean_ctor_set(v___x_2993_, 0, v___x_3000_);
v___x_3002_ = v___x_2993_;
goto v_reusejp_3001_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v___x_3000_);
v___x_3002_ = v_reuseFailAlloc_3003_;
goto v_reusejp_3001_;
}
v_reusejp_3001_:
{
return v___x_3002_;
}
}
}
}
}
else
{
lean_object* v_ks_3040_; lean_object* v_vs_3041_; lean_object* v___x_3043_; uint8_t v_isShared_3044_; uint8_t v_isSharedCheck_3059_; 
v_ks_3040_ = lean_ctor_get(v_x_2981_, 0);
v_vs_3041_ = lean_ctor_get(v_x_2981_, 1);
v_isSharedCheck_3059_ = !lean_is_exclusive(v_x_2981_);
if (v_isSharedCheck_3059_ == 0)
{
v___x_3043_ = v_x_2981_;
v_isShared_3044_ = v_isSharedCheck_3059_;
goto v_resetjp_3042_;
}
else
{
lean_inc(v_vs_3041_);
lean_inc(v_ks_3040_);
lean_dec(v_x_2981_);
v___x_3043_ = lean_box(0);
v_isShared_3044_ = v_isSharedCheck_3059_;
goto v_resetjp_3042_;
}
v_resetjp_3042_:
{
lean_object* v___x_3046_; 
if (v_isShared_3044_ == 0)
{
v___x_3046_ = v___x_3043_;
goto v_reusejp_3045_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v_ks_3040_);
lean_ctor_set(v_reuseFailAlloc_3058_, 1, v_vs_3041_);
v___x_3046_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3045_;
}
v_reusejp_3045_:
{
lean_object* v_newNode_3047_; size_t v___x_3048_; uint8_t v___x_3049_; 
v_newNode_3047_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2___redArg(v___x_3046_, v_x_2984_, v_x_2985_);
v___x_3048_ = ((size_t)7ULL);
v___x_3049_ = lean_usize_dec_le(v___x_3048_, v_x_2983_);
if (v___x_3049_ == 0)
{
lean_object* v___x_3050_; lean_object* v___x_3051_; uint8_t v___x_3052_; 
v___x_3050_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_3047_);
v___x_3051_ = lean_unsigned_to_nat(4u);
v___x_3052_ = lean_nat_dec_lt(v___x_3050_, v___x_3051_);
lean_dec(v___x_3050_);
if (v___x_3052_ == 0)
{
lean_object* v_ks_3053_; lean_object* v_vs_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; 
v_ks_3053_ = lean_ctor_get(v_newNode_3047_, 0);
lean_inc_ref(v_ks_3053_);
v_vs_3054_ = lean_ctor_get(v_newNode_3047_, 1);
lean_inc_ref(v_vs_3054_);
lean_dec_ref(v_newNode_3047_);
v___x_3055_ = lean_unsigned_to_nat(0u);
v___x_3056_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_getLevel_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_3057_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___redArg(v_x_2983_, v_ks_3053_, v_vs_3054_, v___x_3055_, v___x_3056_);
lean_dec_ref(v_vs_3054_);
lean_dec_ref(v_ks_3053_);
return v___x_3057_;
}
else
{
return v_newNode_3047_;
}
}
else
{
return v_newNode_3047_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___redArg(size_t v_depth_3060_, lean_object* v_keys_3061_, lean_object* v_vals_3062_, lean_object* v_i_3063_, lean_object* v_entries_3064_){
_start:
{
lean_object* v___x_3065_; uint8_t v___x_3066_; 
v___x_3065_ = lean_array_get_size(v_keys_3061_);
v___x_3066_ = lean_nat_dec_lt(v_i_3063_, v___x_3065_);
if (v___x_3066_ == 0)
{
lean_dec(v_i_3063_);
return v_entries_3064_;
}
else
{
lean_object* v_k_3067_; lean_object* v_expr_3068_; uint64_t v_configKey_3069_; lean_object* v_v_3070_; uint64_t v___x_3071_; uint64_t v___x_3072_; size_t v_h_3073_; size_t v___x_3074_; lean_object* v___x_3075_; size_t v___x_3076_; size_t v___x_3077_; size_t v___x_3078_; size_t v_h_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
v_k_3067_ = lean_array_fget_borrowed(v_keys_3061_, v_i_3063_);
v_expr_3068_ = lean_ctor_get(v_k_3067_, 0);
v_configKey_3069_ = lean_ctor_get_uint64(v_k_3067_, sizeof(void*)*1);
v_v_3070_ = lean_array_fget_borrowed(v_vals_3062_, v_i_3063_);
v___x_3071_ = l_Lean_Expr_hash(v_expr_3068_);
v___x_3072_ = lean_uint64_mix_hash(v___x_3071_, v_configKey_3069_);
v_h_3073_ = lean_uint64_to_usize(v___x_3072_);
v___x_3074_ = ((size_t)5ULL);
v___x_3075_ = lean_unsigned_to_nat(1u);
v___x_3076_ = ((size_t)1ULL);
v___x_3077_ = lean_usize_sub(v_depth_3060_, v___x_3076_);
v___x_3078_ = lean_usize_mul(v___x_3074_, v___x_3077_);
v_h_3079_ = lean_usize_shift_right(v_h_3073_, v___x_3078_);
v___x_3080_ = lean_nat_add(v_i_3063_, v___x_3075_);
lean_dec(v_i_3063_);
lean_inc(v_v_3070_);
lean_inc(v_k_3067_);
v___x_3081_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg(v_entries_3064_, v_h_3079_, v_depth_3060_, v_k_3067_, v_v_3070_);
v_i_3063_ = v___x_3080_;
v_entries_3064_ = v___x_3081_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_depth_3083_, lean_object* v_keys_3084_, lean_object* v_vals_3085_, lean_object* v_i_3086_, lean_object* v_entries_3087_){
_start:
{
size_t v_depth_boxed_3088_; lean_object* v_res_3089_; 
v_depth_boxed_3088_ = lean_unbox_usize(v_depth_3083_);
lean_dec(v_depth_3083_);
v_res_3089_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___redArg(v_depth_boxed_3088_, v_keys_3084_, v_vals_3085_, v_i_3086_, v_entries_3087_);
lean_dec_ref(v_vals_3085_);
lean_dec_ref(v_keys_3084_);
return v_res_3089_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg___boxed(lean_object* v_x_3090_, lean_object* v_x_3091_, lean_object* v_x_3092_, lean_object* v_x_3093_, lean_object* v_x_3094_){
_start:
{
size_t v_x_3752__boxed_3095_; size_t v_x_3753__boxed_3096_; lean_object* v_res_3097_; 
v_x_3752__boxed_3095_ = lean_unbox_usize(v_x_3091_);
lean_dec(v_x_3091_);
v_x_3753__boxed_3096_ = lean_unbox_usize(v_x_3092_);
lean_dec(v_x_3092_);
v_res_3097_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg(v_x_3090_, v_x_3752__boxed_3095_, v_x_3753__boxed_3096_, v_x_3093_, v_x_3094_);
return v_res_3097_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1___redArg(lean_object* v_x_3098_, lean_object* v_x_3099_, lean_object* v_x_3100_){
_start:
{
lean_object* v_expr_3101_; uint64_t v_configKey_3102_; uint64_t v___x_3103_; uint64_t v___x_3104_; size_t v___x_3105_; size_t v___x_3106_; lean_object* v___x_3107_; 
v_expr_3101_ = lean_ctor_get(v_x_3099_, 0);
v_configKey_3102_ = lean_ctor_get_uint64(v_x_3099_, sizeof(void*)*1);
v___x_3103_ = l_Lean_Expr_hash(v_expr_3101_);
v___x_3104_ = lean_uint64_mix_hash(v___x_3103_, v_configKey_3102_);
v___x_3105_ = lean_uint64_to_usize(v___x_3104_);
v___x_3106_ = ((size_t)1ULL);
v___x_3107_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg(v_x_3098_, v___x_3105_, v___x_3106_, v_x_3099_, v_x_3100_);
return v___x_3107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___redArg(lean_object* v_keys_3108_, lean_object* v_vals_3109_, lean_object* v_i_3110_, lean_object* v_k_3111_){
_start:
{
lean_object* v___x_3112_; uint8_t v___x_3113_; 
v___x_3112_ = lean_array_get_size(v_keys_3108_);
v___x_3113_ = lean_nat_dec_lt(v_i_3110_, v___x_3112_);
if (v___x_3113_ == 0)
{
lean_object* v___x_3114_; 
lean_dec(v_i_3110_);
v___x_3114_ = lean_box(0);
return v___x_3114_;
}
else
{
lean_object* v_expr_3115_; uint64_t v_configKey_3116_; lean_object* v_k_x27_3117_; lean_object* v_expr_3118_; uint64_t v_configKey_3119_; uint64_t v___x_3120_; uint64_t v___x_3121_; uint64_t v___x_3122_; uint64_t v___x_3123_; uint8_t v___x_3124_; 
v_expr_3115_ = lean_ctor_get(v_k_3111_, 0);
v_configKey_3116_ = lean_ctor_get_uint64(v_k_3111_, sizeof(void*)*1);
v_k_x27_3117_ = lean_array_fget_borrowed(v_keys_3108_, v_i_3110_);
v_expr_3118_ = lean_ctor_get(v_k_x27_3117_, 0);
v_configKey_3119_ = lean_ctor_get_uint64(v_k_x27_3117_, sizeof(void*)*1);
v___x_3120_ = l_Lean_Expr_hash(v_expr_3115_);
v___x_3121_ = lean_uint64_mix_hash(v___x_3120_, v_configKey_3116_);
v___x_3122_ = l_Lean_Expr_hash(v_expr_3118_);
v___x_3123_ = lean_uint64_mix_hash(v___x_3122_, v_configKey_3119_);
v___x_3124_ = lean_uint64_dec_eq(v___x_3121_, v___x_3123_);
if (v___x_3124_ == 0)
{
lean_object* v___x_3125_; lean_object* v___x_3126_; 
v___x_3125_ = lean_unsigned_to_nat(1u);
v___x_3126_ = lean_nat_add(v_i_3110_, v___x_3125_);
lean_dec(v_i_3110_);
v_i_3110_ = v___x_3126_;
goto _start;
}
else
{
lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; 
v___x_3128_ = lean_array_fget_borrowed(v_vals_3109_, v_i_3110_);
lean_dec(v_i_3110_);
lean_inc(v___x_3128_);
lean_inc(v_k_x27_3117_);
v___x_3129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3129_, 0, v_k_x27_3117_);
lean_ctor_set(v___x_3129_, 1, v___x_3128_);
v___x_3130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3130_, 0, v___x_3129_);
return v___x_3130_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_keys_3131_, lean_object* v_vals_3132_, lean_object* v_i_3133_, lean_object* v_k_3134_){
_start:
{
lean_object* v_res_3135_; 
v_res_3135_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___redArg(v_keys_3131_, v_vals_3132_, v_i_3133_, v_k_3134_);
lean_dec_ref(v_k_3134_);
lean_dec_ref(v_vals_3132_);
lean_dec_ref(v_keys_3131_);
return v_res_3135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___redArg(lean_object* v_x_3136_, size_t v_x_3137_, lean_object* v_x_3138_){
_start:
{
if (lean_obj_tag(v_x_3136_) == 0)
{
lean_object* v_es_3139_; lean_object* v___x_3140_; size_t v___x_3141_; size_t v___x_3142_; lean_object* v_j_3143_; lean_object* v___x_3144_; 
v_es_3139_ = lean_ctor_get(v_x_3136_, 0);
v___x_3140_ = lean_box(2);
v___x_3141_ = ((size_t)31ULL);
v___x_3142_ = lean_usize_land(v_x_3137_, v___x_3141_);
v_j_3143_ = lean_usize_to_nat(v___x_3142_);
v___x_3144_ = lean_array_get_borrowed(v___x_3140_, v_es_3139_, v_j_3143_);
lean_dec(v_j_3143_);
switch(lean_obj_tag(v___x_3144_))
{
case 0:
{
lean_object* v_key_3145_; lean_object* v_val_3146_; lean_object* v_expr_3147_; uint64_t v_configKey_3148_; lean_object* v_expr_3149_; uint64_t v_configKey_3150_; uint64_t v___x_3151_; uint64_t v___x_3152_; uint64_t v___x_3153_; uint64_t v___x_3154_; uint8_t v___x_3155_; 
v_key_3145_ = lean_ctor_get(v___x_3144_, 0);
v_val_3146_ = lean_ctor_get(v___x_3144_, 1);
v_expr_3147_ = lean_ctor_get(v_x_3138_, 0);
v_configKey_3148_ = lean_ctor_get_uint64(v_x_3138_, sizeof(void*)*1);
v_expr_3149_ = lean_ctor_get(v_key_3145_, 0);
v_configKey_3150_ = lean_ctor_get_uint64(v_key_3145_, sizeof(void*)*1);
v___x_3151_ = l_Lean_Expr_hash(v_expr_3147_);
v___x_3152_ = lean_uint64_mix_hash(v___x_3151_, v_configKey_3148_);
v___x_3153_ = l_Lean_Expr_hash(v_expr_3149_);
v___x_3154_ = lean_uint64_mix_hash(v___x_3153_, v_configKey_3150_);
v___x_3155_ = lean_uint64_dec_eq(v___x_3152_, v___x_3154_);
if (v___x_3155_ == 0)
{
lean_object* v___x_3156_; 
v___x_3156_ = lean_box(0);
return v___x_3156_;
}
else
{
lean_object* v___x_3157_; lean_object* v___x_3158_; 
lean_inc(v_val_3146_);
lean_inc(v_key_3145_);
v___x_3157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3157_, 0, v_key_3145_);
lean_ctor_set(v___x_3157_, 1, v_val_3146_);
v___x_3158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3158_, 0, v___x_3157_);
return v___x_3158_;
}
}
case 1:
{
lean_object* v_node_3159_; size_t v___x_3160_; size_t v___x_3161_; 
v_node_3159_ = lean_ctor_get(v___x_3144_, 0);
v___x_3160_ = ((size_t)5ULL);
v___x_3161_ = lean_usize_shift_right(v_x_3137_, v___x_3160_);
v_x_3136_ = v_node_3159_;
v_x_3137_ = v___x_3161_;
goto _start;
}
default: 
{
lean_object* v___x_3163_; 
v___x_3163_ = lean_box(0);
return v___x_3163_;
}
}
}
else
{
lean_object* v_ks_3164_; lean_object* v_vs_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; 
v_ks_3164_ = lean_ctor_get(v_x_3136_, 0);
v_vs_3165_ = lean_ctor_get(v_x_3136_, 1);
v___x_3166_ = lean_unsigned_to_nat(0u);
v___x_3167_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___redArg(v_ks_3164_, v_vs_3165_, v___x_3166_, v_x_3138_);
return v___x_3167_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___redArg___boxed(lean_object* v_x_3168_, lean_object* v_x_3169_, lean_object* v_x_3170_){
_start:
{
size_t v_x_3978__boxed_3171_; lean_object* v_res_3172_; 
v_x_3978__boxed_3171_ = lean_unbox_usize(v_x_3169_);
lean_dec(v_x_3169_);
v_res_3172_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___redArg(v_x_3168_, v_x_3978__boxed_3171_, v_x_3170_);
lean_dec_ref(v_x_3170_);
lean_dec_ref(v_x_3168_);
return v_res_3172_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(lean_object* v_x_3173_, lean_object* v_x_3174_){
_start:
{
lean_object* v_expr_3175_; uint64_t v_configKey_3176_; uint64_t v___x_3177_; uint64_t v___x_3178_; size_t v___x_3179_; lean_object* v___x_3180_; 
v_expr_3175_ = lean_ctor_get(v_x_3174_, 0);
v_configKey_3176_ = lean_ctor_get_uint64(v_x_3174_, sizeof(void*)*1);
v___x_3177_ = l_Lean_Expr_hash(v_expr_3175_);
v___x_3178_ = lean_uint64_mix_hash(v___x_3177_, v_configKey_3176_);
v___x_3179_ = lean_uint64_to_usize(v___x_3178_);
v___x_3180_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___redArg(v_x_3173_, v___x_3179_, v_x_3174_);
return v___x_3180_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg___boxed(lean_object* v_x_3181_, lean_object* v_x_3182_){
_start:
{
lean_object* v_res_3183_; 
v_res_3183_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(v_x_3181_, v_x_3182_);
lean_dec_ref(v_x_3182_);
lean_dec_ref(v_x_3181_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9_spec__11(lean_object* v_xs_3184_, lean_object* v_v_3185_, lean_object* v_i_3186_){
_start:
{
lean_object* v___x_3187_; uint8_t v___x_3188_; 
v___x_3187_ = lean_array_get_size(v_xs_3184_);
v___x_3188_ = lean_nat_dec_lt(v_i_3186_, v___x_3187_);
if (v___x_3188_ == 0)
{
lean_object* v___x_3189_; 
lean_dec(v_i_3186_);
v___x_3189_ = lean_box(0);
return v___x_3189_;
}
else
{
lean_object* v___x_3190_; lean_object* v_expr_3191_; uint64_t v_configKey_3192_; lean_object* v_expr_3193_; uint64_t v_configKey_3194_; uint64_t v___x_3195_; uint64_t v___x_3196_; uint64_t v___x_3197_; uint64_t v___x_3198_; uint8_t v___x_3199_; 
v___x_3190_ = lean_array_fget_borrowed(v_xs_3184_, v_i_3186_);
v_expr_3191_ = lean_ctor_get(v___x_3190_, 0);
v_configKey_3192_ = lean_ctor_get_uint64(v___x_3190_, sizeof(void*)*1);
v_expr_3193_ = lean_ctor_get(v_v_3185_, 0);
v_configKey_3194_ = lean_ctor_get_uint64(v_v_3185_, sizeof(void*)*1);
v___x_3195_ = l_Lean_Expr_hash(v_expr_3191_);
v___x_3196_ = lean_uint64_mix_hash(v___x_3195_, v_configKey_3192_);
v___x_3197_ = l_Lean_Expr_hash(v_expr_3193_);
v___x_3198_ = lean_uint64_mix_hash(v___x_3197_, v_configKey_3194_);
v___x_3199_ = lean_uint64_dec_eq(v___x_3196_, v___x_3198_);
if (v___x_3199_ == 0)
{
lean_object* v___x_3200_; lean_object* v___x_3201_; 
v___x_3200_ = lean_unsigned_to_nat(1u);
v___x_3201_ = lean_nat_add(v_i_3186_, v___x_3200_);
lean_dec(v_i_3186_);
v_i_3186_ = v___x_3201_;
goto _start;
}
else
{
lean_object* v___x_3203_; 
v___x_3203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3203_, 0, v_i_3186_);
return v___x_3203_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9_spec__11___boxed(lean_object* v_xs_3204_, lean_object* v_v_3205_, lean_object* v_i_3206_){
_start:
{
lean_object* v_res_3207_; 
v_res_3207_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9_spec__11(v_xs_3204_, v_v_3205_, v_i_3206_);
lean_dec_ref(v_v_3205_);
lean_dec_ref(v_xs_3204_);
return v_res_3207_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9(lean_object* v_xs_3208_, lean_object* v_v_3209_){
_start:
{
lean_object* v___x_3210_; lean_object* v___x_3211_; 
v___x_3210_ = lean_unsigned_to_nat(0u);
v___x_3211_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9_spec__11(v_xs_3208_, v_v_3209_, v___x_3210_);
return v___x_3211_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9___boxed(lean_object* v_xs_3212_, lean_object* v_v_3213_){
_start:
{
lean_object* v_res_3214_; 
v_res_3214_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9(v_xs_3212_, v_v_3213_);
lean_dec_ref(v_v_3213_);
lean_dec_ref(v_xs_3212_);
return v_res_3214_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___redArg(lean_object* v_x_3215_, size_t v_x_3216_, lean_object* v_x_3217_){
_start:
{
if (lean_obj_tag(v_x_3215_) == 0)
{
lean_object* v_es_3218_; lean_object* v___x_3219_; size_t v___x_3220_; size_t v___x_3221_; lean_object* v_j_3222_; lean_object* v_entry_3223_; 
v_es_3218_ = lean_ctor_get(v_x_3215_, 0);
v___x_3219_ = lean_box(2);
v___x_3220_ = ((size_t)31ULL);
v___x_3221_ = lean_usize_land(v_x_3216_, v___x_3220_);
v_j_3222_ = lean_usize_to_nat(v___x_3221_);
v_entry_3223_ = lean_array_get(v___x_3219_, v_es_3218_, v_j_3222_);
switch(lean_obj_tag(v_entry_3223_))
{
case 0:
{
lean_object* v_key_3224_; lean_object* v_expr_3225_; uint64_t v_configKey_3226_; lean_object* v_expr_3227_; uint64_t v_configKey_3228_; uint64_t v___x_3229_; uint64_t v___x_3230_; uint64_t v___x_3231_; uint64_t v___x_3232_; uint8_t v___x_3233_; 
v_key_3224_ = lean_ctor_get(v_entry_3223_, 0);
lean_inc(v_key_3224_);
lean_dec_ref_known(v_entry_3223_, 2);
v_expr_3225_ = lean_ctor_get(v_x_3217_, 0);
v_configKey_3226_ = lean_ctor_get_uint64(v_x_3217_, sizeof(void*)*1);
v_expr_3227_ = lean_ctor_get(v_key_3224_, 0);
lean_inc_ref(v_expr_3227_);
v_configKey_3228_ = lean_ctor_get_uint64(v_key_3224_, sizeof(void*)*1);
lean_dec(v_key_3224_);
v___x_3229_ = l_Lean_Expr_hash(v_expr_3225_);
v___x_3230_ = lean_uint64_mix_hash(v___x_3229_, v_configKey_3226_);
v___x_3231_ = l_Lean_Expr_hash(v_expr_3227_);
lean_dec_ref(v_expr_3227_);
v___x_3232_ = lean_uint64_mix_hash(v___x_3231_, v_configKey_3228_);
v___x_3233_ = lean_uint64_dec_eq(v___x_3230_, v___x_3232_);
if (v___x_3233_ == 0)
{
lean_dec(v_j_3222_);
return v_x_3215_;
}
else
{
lean_object* v___x_3235_; uint8_t v_isShared_3236_; uint8_t v_isSharedCheck_3241_; 
lean_inc_ref(v_es_3218_);
v_isSharedCheck_3241_ = !lean_is_exclusive(v_x_3215_);
if (v_isSharedCheck_3241_ == 0)
{
lean_object* v_unused_3242_; 
v_unused_3242_ = lean_ctor_get(v_x_3215_, 0);
lean_dec(v_unused_3242_);
v___x_3235_ = v_x_3215_;
v_isShared_3236_ = v_isSharedCheck_3241_;
goto v_resetjp_3234_;
}
else
{
lean_dec(v_x_3215_);
v___x_3235_ = lean_box(0);
v_isShared_3236_ = v_isSharedCheck_3241_;
goto v_resetjp_3234_;
}
v_resetjp_3234_:
{
lean_object* v___x_3237_; lean_object* v___x_3239_; 
v___x_3237_ = lean_array_set(v_es_3218_, v_j_3222_, v___x_3219_);
lean_dec(v_j_3222_);
if (v_isShared_3236_ == 0)
{
lean_ctor_set(v___x_3235_, 0, v___x_3237_);
v___x_3239_ = v___x_3235_;
goto v_reusejp_3238_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v___x_3237_);
v___x_3239_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3238_;
}
v_reusejp_3238_:
{
return v___x_3239_;
}
}
}
}
case 1:
{
lean_object* v___x_3244_; uint8_t v_isShared_3245_; uint8_t v_isSharedCheck_3277_; 
lean_inc_ref(v_es_3218_);
v_isSharedCheck_3277_ = !lean_is_exclusive(v_x_3215_);
if (v_isSharedCheck_3277_ == 0)
{
lean_object* v_unused_3278_; 
v_unused_3278_ = lean_ctor_get(v_x_3215_, 0);
lean_dec(v_unused_3278_);
v___x_3244_ = v_x_3215_;
v_isShared_3245_ = v_isSharedCheck_3277_;
goto v_resetjp_3243_;
}
else
{
lean_dec(v_x_3215_);
v___x_3244_ = lean_box(0);
v_isShared_3245_ = v_isSharedCheck_3277_;
goto v_resetjp_3243_;
}
v_resetjp_3243_:
{
lean_object* v_node_3246_; lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3276_; 
v_node_3246_ = lean_ctor_get(v_entry_3223_, 0);
v_isSharedCheck_3276_ = !lean_is_exclusive(v_entry_3223_);
if (v_isSharedCheck_3276_ == 0)
{
v___x_3248_ = v_entry_3223_;
v_isShared_3249_ = v_isSharedCheck_3276_;
goto v_resetjp_3247_;
}
else
{
lean_inc(v_node_3246_);
lean_dec(v_entry_3223_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3276_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
size_t v___x_3250_; lean_object* v_entries_3251_; size_t v___x_3252_; lean_object* v_newNode_3253_; lean_object* v___x_3254_; 
v___x_3250_ = ((size_t)5ULL);
v_entries_3251_ = lean_array_set(v_es_3218_, v_j_3222_, v___x_3219_);
v___x_3252_ = lean_usize_shift_right(v_x_3216_, v___x_3250_);
v_newNode_3253_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___redArg(v_node_3246_, v___x_3252_, v_x_3217_);
lean_inc_ref(v_newNode_3253_);
v___x_3254_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_3253_);
if (lean_obj_tag(v___x_3254_) == 0)
{
lean_object* v___x_3256_; 
if (v_isShared_3249_ == 0)
{
lean_ctor_set(v___x_3248_, 0, v_newNode_3253_);
v___x_3256_ = v___x_3248_;
goto v_reusejp_3255_;
}
else
{
lean_object* v_reuseFailAlloc_3261_; 
v_reuseFailAlloc_3261_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3261_, 0, v_newNode_3253_);
v___x_3256_ = v_reuseFailAlloc_3261_;
goto v_reusejp_3255_;
}
v_reusejp_3255_:
{
lean_object* v___x_3257_; lean_object* v___x_3259_; 
v___x_3257_ = lean_array_set(v_entries_3251_, v_j_3222_, v___x_3256_);
lean_dec(v_j_3222_);
if (v_isShared_3245_ == 0)
{
lean_ctor_set(v___x_3244_, 0, v___x_3257_);
v___x_3259_ = v___x_3244_;
goto v_reusejp_3258_;
}
else
{
lean_object* v_reuseFailAlloc_3260_; 
v_reuseFailAlloc_3260_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3260_, 0, v___x_3257_);
v___x_3259_ = v_reuseFailAlloc_3260_;
goto v_reusejp_3258_;
}
v_reusejp_3258_:
{
return v___x_3259_;
}
}
}
else
{
lean_object* v_val_3262_; lean_object* v_fst_3263_; lean_object* v_snd_3264_; lean_object* v___x_3266_; uint8_t v_isShared_3267_; uint8_t v_isSharedCheck_3275_; 
lean_dec_ref(v_newNode_3253_);
lean_del_object(v___x_3248_);
v_val_3262_ = lean_ctor_get(v___x_3254_, 0);
lean_inc(v_val_3262_);
lean_dec_ref_known(v___x_3254_, 1);
v_fst_3263_ = lean_ctor_get(v_val_3262_, 0);
v_snd_3264_ = lean_ctor_get(v_val_3262_, 1);
v_isSharedCheck_3275_ = !lean_is_exclusive(v_val_3262_);
if (v_isSharedCheck_3275_ == 0)
{
v___x_3266_ = v_val_3262_;
v_isShared_3267_ = v_isSharedCheck_3275_;
goto v_resetjp_3265_;
}
else
{
lean_inc(v_snd_3264_);
lean_inc(v_fst_3263_);
lean_dec(v_val_3262_);
v___x_3266_ = lean_box(0);
v_isShared_3267_ = v_isSharedCheck_3275_;
goto v_resetjp_3265_;
}
v_resetjp_3265_:
{
lean_object* v___x_3269_; 
if (v_isShared_3267_ == 0)
{
v___x_3269_ = v___x_3266_;
goto v_reusejp_3268_;
}
else
{
lean_object* v_reuseFailAlloc_3274_; 
v_reuseFailAlloc_3274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3274_, 0, v_fst_3263_);
lean_ctor_set(v_reuseFailAlloc_3274_, 1, v_snd_3264_);
v___x_3269_ = v_reuseFailAlloc_3274_;
goto v_reusejp_3268_;
}
v_reusejp_3268_:
{
lean_object* v___x_3270_; lean_object* v___x_3272_; 
v___x_3270_ = lean_array_set(v_entries_3251_, v_j_3222_, v___x_3269_);
lean_dec(v_j_3222_);
if (v_isShared_3245_ == 0)
{
lean_ctor_set(v___x_3244_, 0, v___x_3270_);
v___x_3272_ = v___x_3244_;
goto v_reusejp_3271_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v___x_3270_);
v___x_3272_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3271_;
}
v_reusejp_3271_:
{
return v___x_3272_;
}
}
}
}
}
}
}
default: 
{
lean_dec(v_j_3222_);
return v_x_3215_;
}
}
}
else
{
lean_object* v_ks_3279_; lean_object* v_vs_3280_; lean_object* v___x_3282_; uint8_t v_isShared_3283_; uint8_t v_isSharedCheck_3294_; 
v_ks_3279_ = lean_ctor_get(v_x_3215_, 0);
v_vs_3280_ = lean_ctor_get(v_x_3215_, 1);
v_isSharedCheck_3294_ = !lean_is_exclusive(v_x_3215_);
if (v_isSharedCheck_3294_ == 0)
{
v___x_3282_ = v_x_3215_;
v_isShared_3283_ = v_isSharedCheck_3294_;
goto v_resetjp_3281_;
}
else
{
lean_inc(v_vs_3280_);
lean_inc(v_ks_3279_);
lean_dec(v_x_3215_);
v___x_3282_ = lean_box(0);
v_isShared_3283_ = v_isSharedCheck_3294_;
goto v_resetjp_3281_;
}
v_resetjp_3281_:
{
lean_object* v___x_3284_; 
v___x_3284_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5_spec__9(v_ks_3279_, v_x_3217_);
if (lean_obj_tag(v___x_3284_) == 0)
{
lean_object* v___x_3286_; 
if (v_isShared_3283_ == 0)
{
v___x_3286_ = v___x_3282_;
goto v_reusejp_3285_;
}
else
{
lean_object* v_reuseFailAlloc_3287_; 
v_reuseFailAlloc_3287_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3287_, 0, v_ks_3279_);
lean_ctor_set(v_reuseFailAlloc_3287_, 1, v_vs_3280_);
v___x_3286_ = v_reuseFailAlloc_3287_;
goto v_reusejp_3285_;
}
v_reusejp_3285_:
{
return v___x_3286_;
}
}
else
{
lean_object* v_val_3288_; lean_object* v_keys_x27_3289_; lean_object* v_vals_x27_3290_; lean_object* v___x_3292_; 
v_val_3288_ = lean_ctor_get(v___x_3284_, 0);
lean_inc_n(v_val_3288_, 2);
lean_dec_ref_known(v___x_3284_, 1);
v_keys_x27_3289_ = l_Array_eraseIdx___redArg(v_ks_3279_, v_val_3288_);
v_vals_x27_3290_ = l_Array_eraseIdx___redArg(v_vs_3280_, v_val_3288_);
if (v_isShared_3283_ == 0)
{
lean_ctor_set(v___x_3282_, 1, v_vals_x27_3290_);
lean_ctor_set(v___x_3282_, 0, v_keys_x27_3289_);
v___x_3292_ = v___x_3282_;
goto v_reusejp_3291_;
}
else
{
lean_object* v_reuseFailAlloc_3293_; 
v_reuseFailAlloc_3293_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3293_, 0, v_keys_x27_3289_);
lean_ctor_set(v_reuseFailAlloc_3293_, 1, v_vals_x27_3290_);
v___x_3292_ = v_reuseFailAlloc_3293_;
goto v_reusejp_3291_;
}
v_reusejp_3291_:
{
return v___x_3292_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___redArg___boxed(lean_object* v_x_3295_, lean_object* v_x_3296_, lean_object* v_x_3297_){
_start:
{
size_t v_x_4099__boxed_3298_; lean_object* v_res_3299_; 
v_x_4099__boxed_3298_ = lean_unbox_usize(v_x_3296_);
lean_dec(v_x_3296_);
v_res_3299_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___redArg(v_x_3295_, v_x_4099__boxed_3298_, v_x_3297_);
lean_dec_ref(v_x_3297_);
return v_res_3299_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(lean_object* v_x_3300_, lean_object* v_x_3301_){
_start:
{
lean_object* v_expr_3302_; uint64_t v_configKey_3303_; uint64_t v___x_3304_; uint64_t v___x_3305_; size_t v_h_3306_; lean_object* v___x_3307_; 
v_expr_3302_ = lean_ctor_get(v_x_3301_, 0);
v_configKey_3303_ = lean_ctor_get_uint64(v_x_3301_, sizeof(void*)*1);
v___x_3304_ = l_Lean_Expr_hash(v_expr_3302_);
v___x_3305_ = lean_uint64_mix_hash(v___x_3304_, v_configKey_3303_);
v_h_3306_ = lean_uint64_to_usize(v___x_3305_);
v___x_3307_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___redArg(v_x_3300_, v_h_3306_, v_x_3301_);
return v___x_3307_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg___boxed(lean_object* v_x_3308_, lean_object* v_x_3309_){
_start:
{
lean_object* v_res_3310_; 
v_res_3310_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(v_x_3308_, v_x_3309_);
lean_dec_ref(v_x_3309_);
return v_res_3310_;
}
}
static lean_object* _init_l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__1(void){
_start:
{
lean_object* v___x_3312_; lean_object* v___x_3313_; 
v___x_3312_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__0));
v___x_3313_ = l_Lean_stringToMessageData(v___x_3312_);
return v___x_3313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer(lean_object* v_e_3314_, lean_object* v_a_3315_, lean_object* v_a_3316_, lean_object* v_a_3317_, lean_object* v_a_3318_){
_start:
{
switch(lean_obj_tag(v_e_3314_))
{
case 0:
{
lean_object* v_deBruijnIndex_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; 
v_deBruijnIndex_3352_ = lean_ctor_get(v_e_3314_, 0);
lean_inc(v_deBruijnIndex_3352_);
lean_dec_ref_known(v_e_3314_, 1);
v___x_3353_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__1, &l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__1_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___closed__1);
v___x_3354_ = l_Lean_mkBVar(v_deBruijnIndex_3352_);
v___x_3355_ = l_Lean_MessageData_ofExpr(v___x_3354_);
v___x_3356_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3356_, 0, v___x_3353_);
lean_ctor_set(v___x_3356_, 1, v___x_3355_);
v___x_3357_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_3356_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3357_;
}
case 1:
{
lean_object* v_fvarId_3358_; lean_object* v___x_3359_; 
v_fvarId_3358_ = lean_ctor_get(v_e_3314_, 0);
lean_inc(v_fvarId_3358_);
lean_dec_ref_known(v_e_3314_, 1);
v___x_3359_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_3358_, v_a_3315_, v_a_3317_, v_a_3318_);
return v___x_3359_;
}
case 2:
{
lean_object* v_mvarId_3360_; lean_object* v___x_3361_; 
v_mvarId_3360_ = lean_ctor_get(v_e_3314_, 0);
lean_inc(v_mvarId_3360_);
lean_dec_ref_known(v_e_3314_, 1);
v___x_3361_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(v_mvarId_3360_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3361_;
}
case 3:
{
lean_object* v_u_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v_u_3362_ = lean_ctor_get(v_e_3314_, 0);
lean_inc(v_u_3362_);
lean_dec_ref_known(v_e_3314_, 1);
v___x_3363_ = l_Lean_Level_succ___override(v_u_3362_);
v___x_3364_ = l_Lean_mkSort(v___x_3363_);
v___x_3365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3365_, 0, v___x_3364_);
return v___x_3365_;
}
case 4:
{
lean_object* v_declName_3366_; lean_object* v_us_3367_; 
v_declName_3366_ = lean_ctor_get(v_e_3314_, 0);
lean_inc(v_declName_3366_);
v_us_3367_ = lean_ctor_get(v_e_3314_, 1);
lean_inc(v_us_3367_);
if (lean_obj_tag(v_us_3367_) == 0)
{
lean_object* v___x_3384_; 
lean_dec_ref_known(v_e_3314_, 2);
v___x_3384_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType(v_declName_3366_, v_us_3367_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3384_;
}
else
{
uint8_t v_cacheInferType_3385_; 
v_cacheInferType_3385_ = lean_ctor_get_uint8(v_a_3315_, sizeof(void*)*7 + 3);
if (v_cacheInferType_3385_ == 0)
{
lean_dec_ref_known(v_e_3314_, 2);
goto v___jp_3368_;
}
else
{
uint8_t v___x_3386_; 
v___x_3386_ = l_Lean_Expr_hasMVar(v_e_3314_);
if (v___x_3386_ == 0)
{
lean_object* v___x_3387_; 
v___x_3387_ = l_Lean_Meta_mkExprConfigCacheKey___redArg(v_e_3314_, v_a_3315_);
if (lean_obj_tag(v___x_3387_) == 0)
{
lean_object* v_a_3388_; lean_object* v___x_3390_; uint8_t v_isShared_3391_; uint8_t v_isSharedCheck_3493_; 
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
v_isSharedCheck_3493_ = !lean_is_exclusive(v___x_3387_);
if (v_isSharedCheck_3493_ == 0)
{
v___x_3390_ = v___x_3387_;
v_isShared_3391_ = v_isSharedCheck_3493_;
goto v_resetjp_3389_;
}
else
{
lean_inc(v_a_3388_);
lean_dec(v___x_3387_);
v___x_3390_ = lean_box(0);
v_isShared_3391_ = v_isSharedCheck_3493_;
goto v_resetjp_3389_;
}
v_resetjp_3389_:
{
lean_object* v___x_3447_; lean_object* v_cache_3448_; lean_object* v_inferType_3449_; lean_object* v___x_3450_; 
v___x_3447_ = lean_st_ref_get(v_a_3316_);
v_cache_3448_ = lean_ctor_get(v___x_3447_, 1);
lean_inc_ref(v_cache_3448_);
lean_dec(v___x_3447_);
v_inferType_3449_ = lean_ctor_get(v_cache_3448_, 0);
lean_inc_ref(v_inferType_3449_);
lean_dec_ref(v_cache_3448_);
v___x_3450_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(v_inferType_3449_, v_a_3388_);
if (lean_obj_tag(v___x_3450_) == 0)
{
lean_dec_ref(v_inferType_3449_);
lean_del_object(v___x_3390_);
goto v___jp_3433_;
}
else
{
lean_object* v_val_3451_; lean_object* v_fst_3452_; lean_object* v_snd_3453_; lean_object* v_expr_3454_; uint64_t v_configKey_3455_; lean_object* v_expr_3456_; uint64_t v_configKey_3457_; uint8_t v___x_3458_; 
v_val_3451_ = lean_ctor_get(v___x_3450_, 0);
lean_inc(v_val_3451_);
lean_dec_ref_known(v___x_3450_, 1);
v_fst_3452_ = lean_ctor_get(v_val_3451_, 0);
lean_inc(v_fst_3452_);
v_snd_3453_ = lean_ctor_get(v_val_3451_, 1);
lean_inc(v_snd_3453_);
lean_dec(v_val_3451_);
v_expr_3454_ = lean_ctor_get(v_a_3388_, 0);
v_configKey_3455_ = lean_ctor_get_uint64(v_a_3388_, sizeof(void*)*1);
v_expr_3456_ = lean_ctor_get(v_fst_3452_, 0);
lean_inc_ref(v_expr_3456_);
v_configKey_3457_ = lean_ctor_get_uint64(v_fst_3452_, sizeof(void*)*1);
lean_dec(v_fst_3452_);
v___x_3458_ = lean_uint64_dec_eq(v_configKey_3455_, v_configKey_3457_);
if (v___x_3458_ == 0)
{
lean_dec_ref(v_expr_3456_);
lean_dec(v_snd_3453_);
lean_dec_ref(v_inferType_3449_);
lean_del_object(v___x_3390_);
goto v___jp_3433_;
}
else
{
size_t v___x_3459_; uint8_t v___x_3460_; 
v___x_3459_ = ((size_t)64ULL);
v___x_3460_ = lean_expr_equal_budgeted(v_expr_3454_, v_expr_3456_, v___x_3459_);
lean_dec_ref(v_expr_3456_);
switch(v___x_3460_)
{
case 0:
{
lean_dec(v_snd_3453_);
lean_dec_ref(v_inferType_3449_);
lean_del_object(v___x_3390_);
goto v___jp_3433_;
}
case 1:
{
lean_object* v___x_3462_; 
lean_dec_ref(v_inferType_3449_);
lean_dec(v_a_3388_);
lean_dec(v_us_3367_);
lean_dec(v_declName_3366_);
if (v_isShared_3391_ == 0)
{
lean_ctor_set(v___x_3390_, 0, v_snd_3453_);
v___x_3462_ = v___x_3390_;
goto v_reusejp_3461_;
}
else
{
lean_object* v_reuseFailAlloc_3463_; 
v_reuseFailAlloc_3463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3463_, 0, v_snd_3453_);
v___x_3462_ = v_reuseFailAlloc_3463_;
goto v_reusejp_3461_;
}
v_reusejp_3461_:
{
return v___x_3462_;
}
}
default: 
{
lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v_cache_3466_; lean_object* v_mctx_3467_; lean_object* v_zetaDeltaFVarIds_3468_; lean_object* v_postponed_3469_; lean_object* v_diag_3470_; lean_object* v___x_3472_; uint8_t v_isShared_3473_; uint8_t v_isSharedCheck_3492_; 
lean_dec(v_snd_3453_);
lean_del_object(v___x_3390_);
v___x_3464_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(v_inferType_3449_, v_a_3388_);
v___x_3465_ = lean_st_ref_take(v_a_3316_);
v_cache_3466_ = lean_ctor_get(v___x_3465_, 1);
v_mctx_3467_ = lean_ctor_get(v___x_3465_, 0);
v_zetaDeltaFVarIds_3468_ = lean_ctor_get(v___x_3465_, 2);
v_postponed_3469_ = lean_ctor_get(v___x_3465_, 3);
v_diag_3470_ = lean_ctor_get(v___x_3465_, 4);
v_isSharedCheck_3492_ = !lean_is_exclusive(v___x_3465_);
if (v_isSharedCheck_3492_ == 0)
{
v___x_3472_ = v___x_3465_;
v_isShared_3473_ = v_isSharedCheck_3492_;
goto v_resetjp_3471_;
}
else
{
lean_inc(v_diag_3470_);
lean_inc(v_postponed_3469_);
lean_inc(v_zetaDeltaFVarIds_3468_);
lean_inc(v_cache_3466_);
lean_inc(v_mctx_3467_);
lean_dec(v___x_3465_);
v___x_3472_ = lean_box(0);
v_isShared_3473_ = v_isSharedCheck_3492_;
goto v_resetjp_3471_;
}
v_resetjp_3471_:
{
lean_object* v_funInfo_3474_; lean_object* v_synthInstance_3475_; lean_object* v_whnf_3476_; lean_object* v_defEqTrans_3477_; lean_object* v_defEqPerm_3478_; lean_object* v_unfold_3479_; lean_object* v___x_3481_; uint8_t v_isShared_3482_; uint8_t v_isSharedCheck_3490_; 
v_funInfo_3474_ = lean_ctor_get(v_cache_3466_, 1);
v_synthInstance_3475_ = lean_ctor_get(v_cache_3466_, 2);
v_whnf_3476_ = lean_ctor_get(v_cache_3466_, 3);
v_defEqTrans_3477_ = lean_ctor_get(v_cache_3466_, 4);
v_defEqPerm_3478_ = lean_ctor_get(v_cache_3466_, 5);
v_unfold_3479_ = lean_ctor_get(v_cache_3466_, 6);
v_isSharedCheck_3490_ = !lean_is_exclusive(v_cache_3466_);
if (v_isSharedCheck_3490_ == 0)
{
lean_object* v_unused_3491_; 
v_unused_3491_ = lean_ctor_get(v_cache_3466_, 0);
lean_dec(v_unused_3491_);
v___x_3481_ = v_cache_3466_;
v_isShared_3482_ = v_isSharedCheck_3490_;
goto v_resetjp_3480_;
}
else
{
lean_inc(v_unfold_3479_);
lean_inc(v_defEqPerm_3478_);
lean_inc(v_defEqTrans_3477_);
lean_inc(v_whnf_3476_);
lean_inc(v_synthInstance_3475_);
lean_inc(v_funInfo_3474_);
lean_dec(v_cache_3466_);
v___x_3481_ = lean_box(0);
v_isShared_3482_ = v_isSharedCheck_3490_;
goto v_resetjp_3480_;
}
v_resetjp_3480_:
{
lean_object* v___x_3484_; 
if (v_isShared_3482_ == 0)
{
lean_ctor_set(v___x_3481_, 0, v___x_3464_);
v___x_3484_ = v___x_3481_;
goto v_reusejp_3483_;
}
else
{
lean_object* v_reuseFailAlloc_3489_; 
v_reuseFailAlloc_3489_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3489_, 0, v___x_3464_);
lean_ctor_set(v_reuseFailAlloc_3489_, 1, v_funInfo_3474_);
lean_ctor_set(v_reuseFailAlloc_3489_, 2, v_synthInstance_3475_);
lean_ctor_set(v_reuseFailAlloc_3489_, 3, v_whnf_3476_);
lean_ctor_set(v_reuseFailAlloc_3489_, 4, v_defEqTrans_3477_);
lean_ctor_set(v_reuseFailAlloc_3489_, 5, v_defEqPerm_3478_);
lean_ctor_set(v_reuseFailAlloc_3489_, 6, v_unfold_3479_);
v___x_3484_ = v_reuseFailAlloc_3489_;
goto v_reusejp_3483_;
}
v_reusejp_3483_:
{
lean_object* v___x_3486_; 
if (v_isShared_3473_ == 0)
{
lean_ctor_set(v___x_3472_, 1, v___x_3484_);
v___x_3486_ = v___x_3472_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3488_; 
v_reuseFailAlloc_3488_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3488_, 0, v_mctx_3467_);
lean_ctor_set(v_reuseFailAlloc_3488_, 1, v___x_3484_);
lean_ctor_set(v_reuseFailAlloc_3488_, 2, v_zetaDeltaFVarIds_3468_);
lean_ctor_set(v_reuseFailAlloc_3488_, 3, v_postponed_3469_);
lean_ctor_set(v_reuseFailAlloc_3488_, 4, v_diag_3470_);
v___x_3486_ = v_reuseFailAlloc_3488_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
lean_object* v___x_3487_; 
v___x_3487_ = lean_st_ref_put(v_a_3316_, v___x_3486_);
goto v___jp_3433_;
}
}
}
}
}
}
}
}
v___jp_3392_:
{
lean_object* v___x_3393_; 
v___x_3393_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType(v_declName_3366_, v_us_3367_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
if (lean_obj_tag(v___x_3393_) == 0)
{
lean_object* v_a_3394_; uint8_t v___x_3395_; 
v_a_3394_ = lean_ctor_get(v___x_3393_, 0);
v___x_3395_ = l_Lean_Expr_hasMVar(v_a_3394_);
if (v___x_3395_ == 0)
{
lean_object* v___x_3397_; uint8_t v_isShared_3398_; uint8_t v_isSharedCheck_3431_; 
lean_inc(v_a_3394_);
v_isSharedCheck_3431_ = !lean_is_exclusive(v___x_3393_);
if (v_isSharedCheck_3431_ == 0)
{
lean_object* v_unused_3432_; 
v_unused_3432_ = lean_ctor_get(v___x_3393_, 0);
lean_dec(v_unused_3432_);
v___x_3397_ = v___x_3393_;
v_isShared_3398_ = v_isSharedCheck_3431_;
goto v_resetjp_3396_;
}
else
{
lean_dec(v___x_3393_);
v___x_3397_ = lean_box(0);
v_isShared_3398_ = v_isSharedCheck_3431_;
goto v_resetjp_3396_;
}
v_resetjp_3396_:
{
lean_object* v___x_3399_; lean_object* v_cache_3400_; lean_object* v_mctx_3401_; lean_object* v_zetaDeltaFVarIds_3402_; lean_object* v_postponed_3403_; lean_object* v_diag_3404_; lean_object* v___x_3406_; uint8_t v_isShared_3407_; uint8_t v_isSharedCheck_3430_; 
v___x_3399_ = lean_st_ref_take(v_a_3316_);
v_cache_3400_ = lean_ctor_get(v___x_3399_, 1);
v_mctx_3401_ = lean_ctor_get(v___x_3399_, 0);
v_zetaDeltaFVarIds_3402_ = lean_ctor_get(v___x_3399_, 2);
v_postponed_3403_ = lean_ctor_get(v___x_3399_, 3);
v_diag_3404_ = lean_ctor_get(v___x_3399_, 4);
v_isSharedCheck_3430_ = !lean_is_exclusive(v___x_3399_);
if (v_isSharedCheck_3430_ == 0)
{
v___x_3406_ = v___x_3399_;
v_isShared_3407_ = v_isSharedCheck_3430_;
goto v_resetjp_3405_;
}
else
{
lean_inc(v_diag_3404_);
lean_inc(v_postponed_3403_);
lean_inc(v_zetaDeltaFVarIds_3402_);
lean_inc(v_cache_3400_);
lean_inc(v_mctx_3401_);
lean_dec(v___x_3399_);
v___x_3406_ = lean_box(0);
v_isShared_3407_ = v_isSharedCheck_3430_;
goto v_resetjp_3405_;
}
v_resetjp_3405_:
{
lean_object* v_inferType_3408_; lean_object* v_funInfo_3409_; lean_object* v_synthInstance_3410_; lean_object* v_whnf_3411_; lean_object* v_defEqTrans_3412_; lean_object* v_defEqPerm_3413_; lean_object* v_unfold_3414_; lean_object* v___x_3416_; uint8_t v_isShared_3417_; uint8_t v_isSharedCheck_3429_; 
v_inferType_3408_ = lean_ctor_get(v_cache_3400_, 0);
v_funInfo_3409_ = lean_ctor_get(v_cache_3400_, 1);
v_synthInstance_3410_ = lean_ctor_get(v_cache_3400_, 2);
v_whnf_3411_ = lean_ctor_get(v_cache_3400_, 3);
v_defEqTrans_3412_ = lean_ctor_get(v_cache_3400_, 4);
v_defEqPerm_3413_ = lean_ctor_get(v_cache_3400_, 5);
v_unfold_3414_ = lean_ctor_get(v_cache_3400_, 6);
v_isSharedCheck_3429_ = !lean_is_exclusive(v_cache_3400_);
if (v_isSharedCheck_3429_ == 0)
{
v___x_3416_ = v_cache_3400_;
v_isShared_3417_ = v_isSharedCheck_3429_;
goto v_resetjp_3415_;
}
else
{
lean_inc(v_unfold_3414_);
lean_inc(v_defEqPerm_3413_);
lean_inc(v_defEqTrans_3412_);
lean_inc(v_whnf_3411_);
lean_inc(v_synthInstance_3410_);
lean_inc(v_funInfo_3409_);
lean_inc(v_inferType_3408_);
lean_dec(v_cache_3400_);
v___x_3416_ = lean_box(0);
v_isShared_3417_ = v_isSharedCheck_3429_;
goto v_resetjp_3415_;
}
v_resetjp_3415_:
{
lean_object* v___x_3418_; lean_object* v___x_3420_; 
lean_inc(v_a_3394_);
v___x_3418_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1___redArg(v_inferType_3408_, v_a_3388_, v_a_3394_);
if (v_isShared_3417_ == 0)
{
lean_ctor_set(v___x_3416_, 0, v___x_3418_);
v___x_3420_ = v___x_3416_;
goto v_reusejp_3419_;
}
else
{
lean_object* v_reuseFailAlloc_3428_; 
v_reuseFailAlloc_3428_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3428_, 0, v___x_3418_);
lean_ctor_set(v_reuseFailAlloc_3428_, 1, v_funInfo_3409_);
lean_ctor_set(v_reuseFailAlloc_3428_, 2, v_synthInstance_3410_);
lean_ctor_set(v_reuseFailAlloc_3428_, 3, v_whnf_3411_);
lean_ctor_set(v_reuseFailAlloc_3428_, 4, v_defEqTrans_3412_);
lean_ctor_set(v_reuseFailAlloc_3428_, 5, v_defEqPerm_3413_);
lean_ctor_set(v_reuseFailAlloc_3428_, 6, v_unfold_3414_);
v___x_3420_ = v_reuseFailAlloc_3428_;
goto v_reusejp_3419_;
}
v_reusejp_3419_:
{
lean_object* v___x_3422_; 
if (v_isShared_3407_ == 0)
{
lean_ctor_set(v___x_3406_, 1, v___x_3420_);
v___x_3422_ = v___x_3406_;
goto v_reusejp_3421_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v_mctx_3401_);
lean_ctor_set(v_reuseFailAlloc_3427_, 1, v___x_3420_);
lean_ctor_set(v_reuseFailAlloc_3427_, 2, v_zetaDeltaFVarIds_3402_);
lean_ctor_set(v_reuseFailAlloc_3427_, 3, v_postponed_3403_);
lean_ctor_set(v_reuseFailAlloc_3427_, 4, v_diag_3404_);
v___x_3422_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3421_;
}
v_reusejp_3421_:
{
lean_object* v___x_3423_; lean_object* v___x_3425_; 
v___x_3423_ = lean_st_ref_put(v_a_3316_, v___x_3422_);
if (v_isShared_3398_ == 0)
{
v___x_3425_ = v___x_3397_;
goto v_reusejp_3424_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v_a_3394_);
v___x_3425_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3424_;
}
v_reusejp_3424_:
{
return v___x_3425_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_3388_);
return v___x_3393_;
}
}
else
{
lean_dec(v_a_3388_);
return v___x_3393_;
}
}
v___jp_3433_:
{
lean_object* v_toCold_3434_; lean_object* v_cancelTk_x3f_3435_; 
v_toCold_3434_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3435_ = lean_ctor_get(v_toCold_3434_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3435_) == 1)
{
lean_object* v_val_3436_; uint8_t v___x_3437_; 
v_val_3436_ = lean_ctor_get(v_cancelTk_x3f_3435_, 0);
v___x_3437_ = l_IO_CancelToken_isSet(v_val_3436_);
if (v___x_3437_ == 0)
{
goto v___jp_3392_;
}
else
{
lean_object* v___x_3438_; lean_object* v_a_3439_; lean_object* v___x_3441_; uint8_t v_isShared_3442_; uint8_t v_isSharedCheck_3446_; 
lean_dec(v_a_3388_);
lean_dec(v_us_3367_);
lean_dec(v_declName_3366_);
v___x_3438_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3439_ = lean_ctor_get(v___x_3438_, 0);
v_isSharedCheck_3446_ = !lean_is_exclusive(v___x_3438_);
if (v_isSharedCheck_3446_ == 0)
{
v___x_3441_ = v___x_3438_;
v_isShared_3442_ = v_isSharedCheck_3446_;
goto v_resetjp_3440_;
}
else
{
lean_inc(v_a_3439_);
lean_dec(v___x_3438_);
v___x_3441_ = lean_box(0);
v_isShared_3442_ = v_isSharedCheck_3446_;
goto v_resetjp_3440_;
}
v_resetjp_3440_:
{
lean_object* v___x_3444_; 
if (v_isShared_3442_ == 0)
{
v___x_3444_ = v___x_3441_;
goto v_reusejp_3443_;
}
else
{
lean_object* v_reuseFailAlloc_3445_; 
v_reuseFailAlloc_3445_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3445_, 0, v_a_3439_);
v___x_3444_ = v_reuseFailAlloc_3445_;
goto v_reusejp_3443_;
}
v_reusejp_3443_:
{
return v___x_3444_;
}
}
}
}
else
{
goto v___jp_3392_;
}
}
}
}
else
{
lean_object* v_a_3494_; lean_object* v___x_3496_; uint8_t v_isShared_3497_; uint8_t v_isSharedCheck_3501_; 
lean_dec(v_us_3367_);
lean_dec(v_declName_3366_);
v_a_3494_ = lean_ctor_get(v___x_3387_, 0);
v_isSharedCheck_3501_ = !lean_is_exclusive(v___x_3387_);
if (v_isSharedCheck_3501_ == 0)
{
v___x_3496_ = v___x_3387_;
v_isShared_3497_ = v_isSharedCheck_3501_;
goto v_resetjp_3495_;
}
else
{
lean_inc(v_a_3494_);
lean_dec(v___x_3387_);
v___x_3496_ = lean_box(0);
v_isShared_3497_ = v_isSharedCheck_3501_;
goto v_resetjp_3495_;
}
v_resetjp_3495_:
{
lean_object* v___x_3499_; 
if (v_isShared_3497_ == 0)
{
v___x_3499_ = v___x_3496_;
goto v_reusejp_3498_;
}
else
{
lean_object* v_reuseFailAlloc_3500_; 
v_reuseFailAlloc_3500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3500_, 0, v_a_3494_);
v___x_3499_ = v_reuseFailAlloc_3500_;
goto v_reusejp_3498_;
}
v_reusejp_3498_:
{
return v___x_3499_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3314_, 2);
goto v___jp_3368_;
}
}
}
v___jp_3368_:
{
lean_object* v_toCold_3369_; lean_object* v_cancelTk_x3f_3370_; 
v_toCold_3369_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3370_ = lean_ctor_get(v_toCold_3369_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3370_) == 1)
{
lean_object* v_val_3371_; uint8_t v___x_3372_; 
v_val_3371_ = lean_ctor_get(v_cancelTk_x3f_3370_, 0);
v___x_3372_ = l_IO_CancelToken_isSet(v_val_3371_);
if (v___x_3372_ == 0)
{
lean_object* v___x_3373_; 
v___x_3373_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType(v_declName_3366_, v_us_3367_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3373_;
}
else
{
lean_object* v___x_3374_; lean_object* v_a_3375_; lean_object* v___x_3377_; uint8_t v_isShared_3378_; uint8_t v_isSharedCheck_3382_; 
lean_dec(v_us_3367_);
lean_dec(v_declName_3366_);
v___x_3374_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3375_ = lean_ctor_get(v___x_3374_, 0);
v_isSharedCheck_3382_ = !lean_is_exclusive(v___x_3374_);
if (v_isSharedCheck_3382_ == 0)
{
v___x_3377_ = v___x_3374_;
v_isShared_3378_ = v_isSharedCheck_3382_;
goto v_resetjp_3376_;
}
else
{
lean_inc(v_a_3375_);
lean_dec(v___x_3374_);
v___x_3377_ = lean_box(0);
v_isShared_3378_ = v_isSharedCheck_3382_;
goto v_resetjp_3376_;
}
v_resetjp_3376_:
{
lean_object* v___x_3380_; 
if (v_isShared_3378_ == 0)
{
v___x_3380_ = v___x_3377_;
goto v_reusejp_3379_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v_a_3375_);
v___x_3380_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3379_;
}
v_reusejp_3379_:
{
return v___x_3380_;
}
}
}
}
else
{
lean_object* v___x_3383_; 
v___x_3383_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstType(v_declName_3366_, v_us_3367_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3383_;
}
}
}
case 5:
{
lean_object* v_fn_3502_; uint8_t v_cacheInferType_3503_; lean_object* v_nargs_3504_; lean_object* v___x_3505_; lean_object* v_dummy_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; 
v_fn_3502_ = lean_ctor_get(v_e_3314_, 0);
v_cacheInferType_3503_ = lean_ctor_get_uint8(v_a_3315_, sizeof(void*)*7 + 3);
v_nargs_3504_ = l_Lean_Expr_getAppNumArgs(v_e_3314_);
v___x_3505_ = l_Lean_Expr_getAppFn(v_fn_3502_);
v_dummy_3506_ = lean_obj_once(&l_Lean_Meta_inferProjType___closed__0, &l_Lean_Meta_inferProjType___closed__0_once, _init_l_Lean_Meta_inferProjType___closed__0);
lean_inc(v_nargs_3504_);
v___x_3507_ = lean_mk_array(v_nargs_3504_, v_dummy_3506_);
v___x_3508_ = lean_unsigned_to_nat(1u);
v___x_3509_ = lean_nat_sub(v_nargs_3504_, v___x_3508_);
lean_dec(v_nargs_3504_);
lean_inc_ref(v_e_3314_);
v___x_3510_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_e_3314_, v___x_3507_, v___x_3509_);
if (v_cacheInferType_3503_ == 0)
{
lean_dec_ref_known(v_e_3314_, 2);
goto v___jp_3511_;
}
else
{
uint8_t v___x_3527_; 
v___x_3527_ = l_Lean_Expr_hasMVar(v_e_3314_);
if (v___x_3527_ == 0)
{
lean_object* v___x_3528_; 
v___x_3528_ = l_Lean_Meta_mkExprConfigCacheKey___redArg(v_e_3314_, v_a_3315_);
if (lean_obj_tag(v___x_3528_) == 0)
{
lean_object* v_a_3529_; lean_object* v___x_3531_; uint8_t v_isShared_3532_; uint8_t v_isSharedCheck_3634_; 
v_a_3529_ = lean_ctor_get(v___x_3528_, 0);
v_isSharedCheck_3634_ = !lean_is_exclusive(v___x_3528_);
if (v_isSharedCheck_3634_ == 0)
{
v___x_3531_ = v___x_3528_;
v_isShared_3532_ = v_isSharedCheck_3634_;
goto v_resetjp_3530_;
}
else
{
lean_inc(v_a_3529_);
lean_dec(v___x_3528_);
v___x_3531_ = lean_box(0);
v_isShared_3532_ = v_isSharedCheck_3634_;
goto v_resetjp_3530_;
}
v_resetjp_3530_:
{
lean_object* v___x_3588_; lean_object* v_cache_3589_; lean_object* v_inferType_3590_; lean_object* v___x_3591_; 
v___x_3588_ = lean_st_ref_get(v_a_3316_);
v_cache_3589_ = lean_ctor_get(v___x_3588_, 1);
lean_inc_ref(v_cache_3589_);
lean_dec(v___x_3588_);
v_inferType_3590_ = lean_ctor_get(v_cache_3589_, 0);
lean_inc_ref(v_inferType_3590_);
lean_dec_ref(v_cache_3589_);
v___x_3591_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(v_inferType_3590_, v_a_3529_);
if (lean_obj_tag(v___x_3591_) == 0)
{
lean_dec_ref(v_inferType_3590_);
lean_del_object(v___x_3531_);
goto v___jp_3574_;
}
else
{
lean_object* v_val_3592_; lean_object* v_fst_3593_; lean_object* v_snd_3594_; lean_object* v_expr_3595_; uint64_t v_configKey_3596_; lean_object* v_expr_3597_; uint64_t v_configKey_3598_; uint8_t v___x_3599_; 
v_val_3592_ = lean_ctor_get(v___x_3591_, 0);
lean_inc(v_val_3592_);
lean_dec_ref_known(v___x_3591_, 1);
v_fst_3593_ = lean_ctor_get(v_val_3592_, 0);
lean_inc(v_fst_3593_);
v_snd_3594_ = lean_ctor_get(v_val_3592_, 1);
lean_inc(v_snd_3594_);
lean_dec(v_val_3592_);
v_expr_3595_ = lean_ctor_get(v_a_3529_, 0);
v_configKey_3596_ = lean_ctor_get_uint64(v_a_3529_, sizeof(void*)*1);
v_expr_3597_ = lean_ctor_get(v_fst_3593_, 0);
lean_inc_ref(v_expr_3597_);
v_configKey_3598_ = lean_ctor_get_uint64(v_fst_3593_, sizeof(void*)*1);
lean_dec(v_fst_3593_);
v___x_3599_ = lean_uint64_dec_eq(v_configKey_3596_, v_configKey_3598_);
if (v___x_3599_ == 0)
{
lean_dec_ref(v_expr_3597_);
lean_dec(v_snd_3594_);
lean_dec_ref(v_inferType_3590_);
lean_del_object(v___x_3531_);
goto v___jp_3574_;
}
else
{
size_t v___x_3600_; uint8_t v___x_3601_; 
v___x_3600_ = ((size_t)64ULL);
v___x_3601_ = lean_expr_equal_budgeted(v_expr_3595_, v_expr_3597_, v___x_3600_);
lean_dec_ref(v_expr_3597_);
switch(v___x_3601_)
{
case 0:
{
lean_dec(v_snd_3594_);
lean_dec_ref(v_inferType_3590_);
lean_del_object(v___x_3531_);
goto v___jp_3574_;
}
case 1:
{
lean_object* v___x_3603_; 
lean_dec_ref(v_inferType_3590_);
lean_dec(v_a_3529_);
lean_dec_ref(v___x_3510_);
lean_dec_ref(v___x_3505_);
if (v_isShared_3532_ == 0)
{
lean_ctor_set(v___x_3531_, 0, v_snd_3594_);
v___x_3603_ = v___x_3531_;
goto v_reusejp_3602_;
}
else
{
lean_object* v_reuseFailAlloc_3604_; 
v_reuseFailAlloc_3604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3604_, 0, v_snd_3594_);
v___x_3603_ = v_reuseFailAlloc_3604_;
goto v_reusejp_3602_;
}
v_reusejp_3602_:
{
return v___x_3603_;
}
}
default: 
{
lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v_cache_3607_; lean_object* v_mctx_3608_; lean_object* v_zetaDeltaFVarIds_3609_; lean_object* v_postponed_3610_; lean_object* v_diag_3611_; lean_object* v___x_3613_; uint8_t v_isShared_3614_; uint8_t v_isSharedCheck_3633_; 
lean_dec(v_snd_3594_);
lean_del_object(v___x_3531_);
v___x_3605_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(v_inferType_3590_, v_a_3529_);
v___x_3606_ = lean_st_ref_take(v_a_3316_);
v_cache_3607_ = lean_ctor_get(v___x_3606_, 1);
v_mctx_3608_ = lean_ctor_get(v___x_3606_, 0);
v_zetaDeltaFVarIds_3609_ = lean_ctor_get(v___x_3606_, 2);
v_postponed_3610_ = lean_ctor_get(v___x_3606_, 3);
v_diag_3611_ = lean_ctor_get(v___x_3606_, 4);
v_isSharedCheck_3633_ = !lean_is_exclusive(v___x_3606_);
if (v_isSharedCheck_3633_ == 0)
{
v___x_3613_ = v___x_3606_;
v_isShared_3614_ = v_isSharedCheck_3633_;
goto v_resetjp_3612_;
}
else
{
lean_inc(v_diag_3611_);
lean_inc(v_postponed_3610_);
lean_inc(v_zetaDeltaFVarIds_3609_);
lean_inc(v_cache_3607_);
lean_inc(v_mctx_3608_);
lean_dec(v___x_3606_);
v___x_3613_ = lean_box(0);
v_isShared_3614_ = v_isSharedCheck_3633_;
goto v_resetjp_3612_;
}
v_resetjp_3612_:
{
lean_object* v_funInfo_3615_; lean_object* v_synthInstance_3616_; lean_object* v_whnf_3617_; lean_object* v_defEqTrans_3618_; lean_object* v_defEqPerm_3619_; lean_object* v_unfold_3620_; lean_object* v___x_3622_; uint8_t v_isShared_3623_; uint8_t v_isSharedCheck_3631_; 
v_funInfo_3615_ = lean_ctor_get(v_cache_3607_, 1);
v_synthInstance_3616_ = lean_ctor_get(v_cache_3607_, 2);
v_whnf_3617_ = lean_ctor_get(v_cache_3607_, 3);
v_defEqTrans_3618_ = lean_ctor_get(v_cache_3607_, 4);
v_defEqPerm_3619_ = lean_ctor_get(v_cache_3607_, 5);
v_unfold_3620_ = lean_ctor_get(v_cache_3607_, 6);
v_isSharedCheck_3631_ = !lean_is_exclusive(v_cache_3607_);
if (v_isSharedCheck_3631_ == 0)
{
lean_object* v_unused_3632_; 
v_unused_3632_ = lean_ctor_get(v_cache_3607_, 0);
lean_dec(v_unused_3632_);
v___x_3622_ = v_cache_3607_;
v_isShared_3623_ = v_isSharedCheck_3631_;
goto v_resetjp_3621_;
}
else
{
lean_inc(v_unfold_3620_);
lean_inc(v_defEqPerm_3619_);
lean_inc(v_defEqTrans_3618_);
lean_inc(v_whnf_3617_);
lean_inc(v_synthInstance_3616_);
lean_inc(v_funInfo_3615_);
lean_dec(v_cache_3607_);
v___x_3622_ = lean_box(0);
v_isShared_3623_ = v_isSharedCheck_3631_;
goto v_resetjp_3621_;
}
v_resetjp_3621_:
{
lean_object* v___x_3625_; 
if (v_isShared_3623_ == 0)
{
lean_ctor_set(v___x_3622_, 0, v___x_3605_);
v___x_3625_ = v___x_3622_;
goto v_reusejp_3624_;
}
else
{
lean_object* v_reuseFailAlloc_3630_; 
v_reuseFailAlloc_3630_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3630_, 0, v___x_3605_);
lean_ctor_set(v_reuseFailAlloc_3630_, 1, v_funInfo_3615_);
lean_ctor_set(v_reuseFailAlloc_3630_, 2, v_synthInstance_3616_);
lean_ctor_set(v_reuseFailAlloc_3630_, 3, v_whnf_3617_);
lean_ctor_set(v_reuseFailAlloc_3630_, 4, v_defEqTrans_3618_);
lean_ctor_set(v_reuseFailAlloc_3630_, 5, v_defEqPerm_3619_);
lean_ctor_set(v_reuseFailAlloc_3630_, 6, v_unfold_3620_);
v___x_3625_ = v_reuseFailAlloc_3630_;
goto v_reusejp_3624_;
}
v_reusejp_3624_:
{
lean_object* v___x_3627_; 
if (v_isShared_3614_ == 0)
{
lean_ctor_set(v___x_3613_, 1, v___x_3625_);
v___x_3627_ = v___x_3613_;
goto v_reusejp_3626_;
}
else
{
lean_object* v_reuseFailAlloc_3629_; 
v_reuseFailAlloc_3629_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3629_, 0, v_mctx_3608_);
lean_ctor_set(v_reuseFailAlloc_3629_, 1, v___x_3625_);
lean_ctor_set(v_reuseFailAlloc_3629_, 2, v_zetaDeltaFVarIds_3609_);
lean_ctor_set(v_reuseFailAlloc_3629_, 3, v_postponed_3610_);
lean_ctor_set(v_reuseFailAlloc_3629_, 4, v_diag_3611_);
v___x_3627_ = v_reuseFailAlloc_3629_;
goto v_reusejp_3626_;
}
v_reusejp_3626_:
{
lean_object* v___x_3628_; 
v___x_3628_ = lean_st_ref_put(v_a_3316_, v___x_3627_);
goto v___jp_3574_;
}
}
}
}
}
}
}
}
v___jp_3533_:
{
lean_object* v___x_3534_; 
v___x_3534_ = l_Lean_Meta_inferAppType(v___x_3505_, v___x_3510_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
lean_dec_ref(v___x_3510_);
if (lean_obj_tag(v___x_3534_) == 0)
{
lean_object* v_a_3535_; uint8_t v___x_3536_; 
v_a_3535_ = lean_ctor_get(v___x_3534_, 0);
v___x_3536_ = l_Lean_Expr_hasMVar(v_a_3535_);
if (v___x_3536_ == 0)
{
lean_object* v___x_3538_; uint8_t v_isShared_3539_; uint8_t v_isSharedCheck_3572_; 
lean_inc(v_a_3535_);
v_isSharedCheck_3572_ = !lean_is_exclusive(v___x_3534_);
if (v_isSharedCheck_3572_ == 0)
{
lean_object* v_unused_3573_; 
v_unused_3573_ = lean_ctor_get(v___x_3534_, 0);
lean_dec(v_unused_3573_);
v___x_3538_ = v___x_3534_;
v_isShared_3539_ = v_isSharedCheck_3572_;
goto v_resetjp_3537_;
}
else
{
lean_dec(v___x_3534_);
v___x_3538_ = lean_box(0);
v_isShared_3539_ = v_isSharedCheck_3572_;
goto v_resetjp_3537_;
}
v_resetjp_3537_:
{
lean_object* v___x_3540_; lean_object* v_cache_3541_; lean_object* v_mctx_3542_; lean_object* v_zetaDeltaFVarIds_3543_; lean_object* v_postponed_3544_; lean_object* v_diag_3545_; lean_object* v___x_3547_; uint8_t v_isShared_3548_; uint8_t v_isSharedCheck_3571_; 
v___x_3540_ = lean_st_ref_take(v_a_3316_);
v_cache_3541_ = lean_ctor_get(v___x_3540_, 1);
v_mctx_3542_ = lean_ctor_get(v___x_3540_, 0);
v_zetaDeltaFVarIds_3543_ = lean_ctor_get(v___x_3540_, 2);
v_postponed_3544_ = lean_ctor_get(v___x_3540_, 3);
v_diag_3545_ = lean_ctor_get(v___x_3540_, 4);
v_isSharedCheck_3571_ = !lean_is_exclusive(v___x_3540_);
if (v_isSharedCheck_3571_ == 0)
{
v___x_3547_ = v___x_3540_;
v_isShared_3548_ = v_isSharedCheck_3571_;
goto v_resetjp_3546_;
}
else
{
lean_inc(v_diag_3545_);
lean_inc(v_postponed_3544_);
lean_inc(v_zetaDeltaFVarIds_3543_);
lean_inc(v_cache_3541_);
lean_inc(v_mctx_3542_);
lean_dec(v___x_3540_);
v___x_3547_ = lean_box(0);
v_isShared_3548_ = v_isSharedCheck_3571_;
goto v_resetjp_3546_;
}
v_resetjp_3546_:
{
lean_object* v_inferType_3549_; lean_object* v_funInfo_3550_; lean_object* v_synthInstance_3551_; lean_object* v_whnf_3552_; lean_object* v_defEqTrans_3553_; lean_object* v_defEqPerm_3554_; lean_object* v_unfold_3555_; lean_object* v___x_3557_; uint8_t v_isShared_3558_; uint8_t v_isSharedCheck_3570_; 
v_inferType_3549_ = lean_ctor_get(v_cache_3541_, 0);
v_funInfo_3550_ = lean_ctor_get(v_cache_3541_, 1);
v_synthInstance_3551_ = lean_ctor_get(v_cache_3541_, 2);
v_whnf_3552_ = lean_ctor_get(v_cache_3541_, 3);
v_defEqTrans_3553_ = lean_ctor_get(v_cache_3541_, 4);
v_defEqPerm_3554_ = lean_ctor_get(v_cache_3541_, 5);
v_unfold_3555_ = lean_ctor_get(v_cache_3541_, 6);
v_isSharedCheck_3570_ = !lean_is_exclusive(v_cache_3541_);
if (v_isSharedCheck_3570_ == 0)
{
v___x_3557_ = v_cache_3541_;
v_isShared_3558_ = v_isSharedCheck_3570_;
goto v_resetjp_3556_;
}
else
{
lean_inc(v_unfold_3555_);
lean_inc(v_defEqPerm_3554_);
lean_inc(v_defEqTrans_3553_);
lean_inc(v_whnf_3552_);
lean_inc(v_synthInstance_3551_);
lean_inc(v_funInfo_3550_);
lean_inc(v_inferType_3549_);
lean_dec(v_cache_3541_);
v___x_3557_ = lean_box(0);
v_isShared_3558_ = v_isSharedCheck_3570_;
goto v_resetjp_3556_;
}
v_resetjp_3556_:
{
lean_object* v___x_3559_; lean_object* v___x_3561_; 
lean_inc(v_a_3535_);
v___x_3559_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1___redArg(v_inferType_3549_, v_a_3529_, v_a_3535_);
if (v_isShared_3558_ == 0)
{
lean_ctor_set(v___x_3557_, 0, v___x_3559_);
v___x_3561_ = v___x_3557_;
goto v_reusejp_3560_;
}
else
{
lean_object* v_reuseFailAlloc_3569_; 
v_reuseFailAlloc_3569_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3569_, 0, v___x_3559_);
lean_ctor_set(v_reuseFailAlloc_3569_, 1, v_funInfo_3550_);
lean_ctor_set(v_reuseFailAlloc_3569_, 2, v_synthInstance_3551_);
lean_ctor_set(v_reuseFailAlloc_3569_, 3, v_whnf_3552_);
lean_ctor_set(v_reuseFailAlloc_3569_, 4, v_defEqTrans_3553_);
lean_ctor_set(v_reuseFailAlloc_3569_, 5, v_defEqPerm_3554_);
lean_ctor_set(v_reuseFailAlloc_3569_, 6, v_unfold_3555_);
v___x_3561_ = v_reuseFailAlloc_3569_;
goto v_reusejp_3560_;
}
v_reusejp_3560_:
{
lean_object* v___x_3563_; 
if (v_isShared_3548_ == 0)
{
lean_ctor_set(v___x_3547_, 1, v___x_3561_);
v___x_3563_ = v___x_3547_;
goto v_reusejp_3562_;
}
else
{
lean_object* v_reuseFailAlloc_3568_; 
v_reuseFailAlloc_3568_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3568_, 0, v_mctx_3542_);
lean_ctor_set(v_reuseFailAlloc_3568_, 1, v___x_3561_);
lean_ctor_set(v_reuseFailAlloc_3568_, 2, v_zetaDeltaFVarIds_3543_);
lean_ctor_set(v_reuseFailAlloc_3568_, 3, v_postponed_3544_);
lean_ctor_set(v_reuseFailAlloc_3568_, 4, v_diag_3545_);
v___x_3563_ = v_reuseFailAlloc_3568_;
goto v_reusejp_3562_;
}
v_reusejp_3562_:
{
lean_object* v___x_3564_; lean_object* v___x_3566_; 
v___x_3564_ = lean_st_ref_put(v_a_3316_, v___x_3563_);
if (v_isShared_3539_ == 0)
{
v___x_3566_ = v___x_3538_;
goto v_reusejp_3565_;
}
else
{
lean_object* v_reuseFailAlloc_3567_; 
v_reuseFailAlloc_3567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3567_, 0, v_a_3535_);
v___x_3566_ = v_reuseFailAlloc_3567_;
goto v_reusejp_3565_;
}
v_reusejp_3565_:
{
return v___x_3566_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_3529_);
return v___x_3534_;
}
}
else
{
lean_dec(v_a_3529_);
return v___x_3534_;
}
}
v___jp_3574_:
{
lean_object* v_toCold_3575_; lean_object* v_cancelTk_x3f_3576_; 
v_toCold_3575_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3576_ = lean_ctor_get(v_toCold_3575_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3576_) == 1)
{
lean_object* v_val_3577_; uint8_t v___x_3578_; 
v_val_3577_ = lean_ctor_get(v_cancelTk_x3f_3576_, 0);
v___x_3578_ = l_IO_CancelToken_isSet(v_val_3577_);
if (v___x_3578_ == 0)
{
goto v___jp_3533_;
}
else
{
lean_object* v___x_3579_; lean_object* v_a_3580_; lean_object* v___x_3582_; uint8_t v_isShared_3583_; uint8_t v_isSharedCheck_3587_; 
lean_dec(v_a_3529_);
lean_dec_ref(v___x_3510_);
lean_dec_ref(v___x_3505_);
v___x_3579_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3580_ = lean_ctor_get(v___x_3579_, 0);
v_isSharedCheck_3587_ = !lean_is_exclusive(v___x_3579_);
if (v_isSharedCheck_3587_ == 0)
{
v___x_3582_ = v___x_3579_;
v_isShared_3583_ = v_isSharedCheck_3587_;
goto v_resetjp_3581_;
}
else
{
lean_inc(v_a_3580_);
lean_dec(v___x_3579_);
v___x_3582_ = lean_box(0);
v_isShared_3583_ = v_isSharedCheck_3587_;
goto v_resetjp_3581_;
}
v_resetjp_3581_:
{
lean_object* v___x_3585_; 
if (v_isShared_3583_ == 0)
{
v___x_3585_ = v___x_3582_;
goto v_reusejp_3584_;
}
else
{
lean_object* v_reuseFailAlloc_3586_; 
v_reuseFailAlloc_3586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3586_, 0, v_a_3580_);
v___x_3585_ = v_reuseFailAlloc_3586_;
goto v_reusejp_3584_;
}
v_reusejp_3584_:
{
return v___x_3585_;
}
}
}
}
else
{
goto v___jp_3533_;
}
}
}
}
else
{
lean_object* v_a_3635_; lean_object* v___x_3637_; uint8_t v_isShared_3638_; uint8_t v_isSharedCheck_3642_; 
lean_dec_ref(v___x_3510_);
lean_dec_ref(v___x_3505_);
v_a_3635_ = lean_ctor_get(v___x_3528_, 0);
v_isSharedCheck_3642_ = !lean_is_exclusive(v___x_3528_);
if (v_isSharedCheck_3642_ == 0)
{
v___x_3637_ = v___x_3528_;
v_isShared_3638_ = v_isSharedCheck_3642_;
goto v_resetjp_3636_;
}
else
{
lean_inc(v_a_3635_);
lean_dec(v___x_3528_);
v___x_3637_ = lean_box(0);
v_isShared_3638_ = v_isSharedCheck_3642_;
goto v_resetjp_3636_;
}
v_resetjp_3636_:
{
lean_object* v___x_3640_; 
if (v_isShared_3638_ == 0)
{
v___x_3640_ = v___x_3637_;
goto v_reusejp_3639_;
}
else
{
lean_object* v_reuseFailAlloc_3641_; 
v_reuseFailAlloc_3641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3641_, 0, v_a_3635_);
v___x_3640_ = v_reuseFailAlloc_3641_;
goto v_reusejp_3639_;
}
v_reusejp_3639_:
{
return v___x_3640_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3314_, 2);
goto v___jp_3511_;
}
}
v___jp_3511_:
{
lean_object* v_toCold_3512_; lean_object* v_cancelTk_x3f_3513_; 
v_toCold_3512_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3513_ = lean_ctor_get(v_toCold_3512_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3513_) == 1)
{
lean_object* v_val_3514_; uint8_t v___x_3515_; 
v_val_3514_ = lean_ctor_get(v_cancelTk_x3f_3513_, 0);
v___x_3515_ = l_IO_CancelToken_isSet(v_val_3514_);
if (v___x_3515_ == 0)
{
lean_object* v___x_3516_; 
v___x_3516_ = l_Lean_Meta_inferAppType(v___x_3505_, v___x_3510_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
lean_dec_ref(v___x_3510_);
return v___x_3516_;
}
else
{
lean_object* v___x_3517_; lean_object* v_a_3518_; lean_object* v___x_3520_; uint8_t v_isShared_3521_; uint8_t v_isSharedCheck_3525_; 
lean_dec_ref(v___x_3510_);
lean_dec_ref(v___x_3505_);
v___x_3517_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3518_ = lean_ctor_get(v___x_3517_, 0);
v_isSharedCheck_3525_ = !lean_is_exclusive(v___x_3517_);
if (v_isSharedCheck_3525_ == 0)
{
v___x_3520_ = v___x_3517_;
v_isShared_3521_ = v_isSharedCheck_3525_;
goto v_resetjp_3519_;
}
else
{
lean_inc(v_a_3518_);
lean_dec(v___x_3517_);
v___x_3520_ = lean_box(0);
v_isShared_3521_ = v_isSharedCheck_3525_;
goto v_resetjp_3519_;
}
v_resetjp_3519_:
{
lean_object* v___x_3523_; 
if (v_isShared_3521_ == 0)
{
v___x_3523_ = v___x_3520_;
goto v_reusejp_3522_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v_a_3518_);
v___x_3523_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3522_;
}
v_reusejp_3522_:
{
return v___x_3523_;
}
}
}
}
else
{
lean_object* v___x_3526_; 
v___x_3526_ = l_Lean_Meta_inferAppType(v___x_3505_, v___x_3510_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
lean_dec_ref(v___x_3510_);
return v___x_3526_;
}
}
}
case 7:
{
uint8_t v_cacheInferType_3643_; 
v_cacheInferType_3643_ = lean_ctor_get_uint8(v_a_3315_, sizeof(void*)*7 + 3);
if (v_cacheInferType_3643_ == 0)
{
goto v___jp_3320_;
}
else
{
uint8_t v___x_3644_; 
v___x_3644_ = l_Lean_Expr_hasMVar(v_e_3314_);
if (v___x_3644_ == 0)
{
lean_object* v___x_3645_; 
lean_inc_ref(v_e_3314_);
v___x_3645_ = l_Lean_Meta_mkExprConfigCacheKey___redArg(v_e_3314_, v_a_3315_);
if (lean_obj_tag(v___x_3645_) == 0)
{
lean_object* v_a_3646_; lean_object* v___x_3648_; uint8_t v_isShared_3649_; uint8_t v_isSharedCheck_3751_; 
v_a_3646_ = lean_ctor_get(v___x_3645_, 0);
v_isSharedCheck_3751_ = !lean_is_exclusive(v___x_3645_);
if (v_isSharedCheck_3751_ == 0)
{
v___x_3648_ = v___x_3645_;
v_isShared_3649_ = v_isSharedCheck_3751_;
goto v_resetjp_3647_;
}
else
{
lean_inc(v_a_3646_);
lean_dec(v___x_3645_);
v___x_3648_ = lean_box(0);
v_isShared_3649_ = v_isSharedCheck_3751_;
goto v_resetjp_3647_;
}
v_resetjp_3647_:
{
lean_object* v___x_3705_; lean_object* v_cache_3706_; lean_object* v_inferType_3707_; lean_object* v___x_3708_; 
v___x_3705_ = lean_st_ref_get(v_a_3316_);
v_cache_3706_ = lean_ctor_get(v___x_3705_, 1);
lean_inc_ref(v_cache_3706_);
lean_dec(v___x_3705_);
v_inferType_3707_ = lean_ctor_get(v_cache_3706_, 0);
lean_inc_ref(v_inferType_3707_);
lean_dec_ref(v_cache_3706_);
v___x_3708_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(v_inferType_3707_, v_a_3646_);
if (lean_obj_tag(v___x_3708_) == 0)
{
lean_dec_ref(v_inferType_3707_);
lean_del_object(v___x_3648_);
goto v___jp_3691_;
}
else
{
lean_object* v_val_3709_; lean_object* v_fst_3710_; lean_object* v_snd_3711_; lean_object* v_expr_3712_; uint64_t v_configKey_3713_; lean_object* v_expr_3714_; uint64_t v_configKey_3715_; uint8_t v___x_3716_; 
v_val_3709_ = lean_ctor_get(v___x_3708_, 0);
lean_inc(v_val_3709_);
lean_dec_ref_known(v___x_3708_, 1);
v_fst_3710_ = lean_ctor_get(v_val_3709_, 0);
lean_inc(v_fst_3710_);
v_snd_3711_ = lean_ctor_get(v_val_3709_, 1);
lean_inc(v_snd_3711_);
lean_dec(v_val_3709_);
v_expr_3712_ = lean_ctor_get(v_a_3646_, 0);
v_configKey_3713_ = lean_ctor_get_uint64(v_a_3646_, sizeof(void*)*1);
v_expr_3714_ = lean_ctor_get(v_fst_3710_, 0);
lean_inc_ref(v_expr_3714_);
v_configKey_3715_ = lean_ctor_get_uint64(v_fst_3710_, sizeof(void*)*1);
lean_dec(v_fst_3710_);
v___x_3716_ = lean_uint64_dec_eq(v_configKey_3713_, v_configKey_3715_);
if (v___x_3716_ == 0)
{
lean_dec_ref(v_expr_3714_);
lean_dec(v_snd_3711_);
lean_dec_ref(v_inferType_3707_);
lean_del_object(v___x_3648_);
goto v___jp_3691_;
}
else
{
size_t v___x_3717_; uint8_t v___x_3718_; 
v___x_3717_ = ((size_t)64ULL);
v___x_3718_ = lean_expr_equal_budgeted(v_expr_3712_, v_expr_3714_, v___x_3717_);
lean_dec_ref(v_expr_3714_);
switch(v___x_3718_)
{
case 0:
{
lean_dec(v_snd_3711_);
lean_dec_ref(v_inferType_3707_);
lean_del_object(v___x_3648_);
goto v___jp_3691_;
}
case 1:
{
lean_object* v___x_3720_; 
lean_dec_ref(v_inferType_3707_);
lean_dec(v_a_3646_);
lean_dec_ref_known(v_e_3314_, 3);
if (v_isShared_3649_ == 0)
{
lean_ctor_set(v___x_3648_, 0, v_snd_3711_);
v___x_3720_ = v___x_3648_;
goto v_reusejp_3719_;
}
else
{
lean_object* v_reuseFailAlloc_3721_; 
v_reuseFailAlloc_3721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3721_, 0, v_snd_3711_);
v___x_3720_ = v_reuseFailAlloc_3721_;
goto v_reusejp_3719_;
}
v_reusejp_3719_:
{
return v___x_3720_;
}
}
default: 
{
lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v_cache_3724_; lean_object* v_mctx_3725_; lean_object* v_zetaDeltaFVarIds_3726_; lean_object* v_postponed_3727_; lean_object* v_diag_3728_; lean_object* v___x_3730_; uint8_t v_isShared_3731_; uint8_t v_isSharedCheck_3750_; 
lean_dec(v_snd_3711_);
lean_del_object(v___x_3648_);
v___x_3722_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(v_inferType_3707_, v_a_3646_);
v___x_3723_ = lean_st_ref_take(v_a_3316_);
v_cache_3724_ = lean_ctor_get(v___x_3723_, 1);
v_mctx_3725_ = lean_ctor_get(v___x_3723_, 0);
v_zetaDeltaFVarIds_3726_ = lean_ctor_get(v___x_3723_, 2);
v_postponed_3727_ = lean_ctor_get(v___x_3723_, 3);
v_diag_3728_ = lean_ctor_get(v___x_3723_, 4);
v_isSharedCheck_3750_ = !lean_is_exclusive(v___x_3723_);
if (v_isSharedCheck_3750_ == 0)
{
v___x_3730_ = v___x_3723_;
v_isShared_3731_ = v_isSharedCheck_3750_;
goto v_resetjp_3729_;
}
else
{
lean_inc(v_diag_3728_);
lean_inc(v_postponed_3727_);
lean_inc(v_zetaDeltaFVarIds_3726_);
lean_inc(v_cache_3724_);
lean_inc(v_mctx_3725_);
lean_dec(v___x_3723_);
v___x_3730_ = lean_box(0);
v_isShared_3731_ = v_isSharedCheck_3750_;
goto v_resetjp_3729_;
}
v_resetjp_3729_:
{
lean_object* v_funInfo_3732_; lean_object* v_synthInstance_3733_; lean_object* v_whnf_3734_; lean_object* v_defEqTrans_3735_; lean_object* v_defEqPerm_3736_; lean_object* v_unfold_3737_; lean_object* v___x_3739_; uint8_t v_isShared_3740_; uint8_t v_isSharedCheck_3748_; 
v_funInfo_3732_ = lean_ctor_get(v_cache_3724_, 1);
v_synthInstance_3733_ = lean_ctor_get(v_cache_3724_, 2);
v_whnf_3734_ = lean_ctor_get(v_cache_3724_, 3);
v_defEqTrans_3735_ = lean_ctor_get(v_cache_3724_, 4);
v_defEqPerm_3736_ = lean_ctor_get(v_cache_3724_, 5);
v_unfold_3737_ = lean_ctor_get(v_cache_3724_, 6);
v_isSharedCheck_3748_ = !lean_is_exclusive(v_cache_3724_);
if (v_isSharedCheck_3748_ == 0)
{
lean_object* v_unused_3749_; 
v_unused_3749_ = lean_ctor_get(v_cache_3724_, 0);
lean_dec(v_unused_3749_);
v___x_3739_ = v_cache_3724_;
v_isShared_3740_ = v_isSharedCheck_3748_;
goto v_resetjp_3738_;
}
else
{
lean_inc(v_unfold_3737_);
lean_inc(v_defEqPerm_3736_);
lean_inc(v_defEqTrans_3735_);
lean_inc(v_whnf_3734_);
lean_inc(v_synthInstance_3733_);
lean_inc(v_funInfo_3732_);
lean_dec(v_cache_3724_);
v___x_3739_ = lean_box(0);
v_isShared_3740_ = v_isSharedCheck_3748_;
goto v_resetjp_3738_;
}
v_resetjp_3738_:
{
lean_object* v___x_3742_; 
if (v_isShared_3740_ == 0)
{
lean_ctor_set(v___x_3739_, 0, v___x_3722_);
v___x_3742_ = v___x_3739_;
goto v_reusejp_3741_;
}
else
{
lean_object* v_reuseFailAlloc_3747_; 
v_reuseFailAlloc_3747_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3747_, 0, v___x_3722_);
lean_ctor_set(v_reuseFailAlloc_3747_, 1, v_funInfo_3732_);
lean_ctor_set(v_reuseFailAlloc_3747_, 2, v_synthInstance_3733_);
lean_ctor_set(v_reuseFailAlloc_3747_, 3, v_whnf_3734_);
lean_ctor_set(v_reuseFailAlloc_3747_, 4, v_defEqTrans_3735_);
lean_ctor_set(v_reuseFailAlloc_3747_, 5, v_defEqPerm_3736_);
lean_ctor_set(v_reuseFailAlloc_3747_, 6, v_unfold_3737_);
v___x_3742_ = v_reuseFailAlloc_3747_;
goto v_reusejp_3741_;
}
v_reusejp_3741_:
{
lean_object* v___x_3744_; 
if (v_isShared_3731_ == 0)
{
lean_ctor_set(v___x_3730_, 1, v___x_3742_);
v___x_3744_ = v___x_3730_;
goto v_reusejp_3743_;
}
else
{
lean_object* v_reuseFailAlloc_3746_; 
v_reuseFailAlloc_3746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3746_, 0, v_mctx_3725_);
lean_ctor_set(v_reuseFailAlloc_3746_, 1, v___x_3742_);
lean_ctor_set(v_reuseFailAlloc_3746_, 2, v_zetaDeltaFVarIds_3726_);
lean_ctor_set(v_reuseFailAlloc_3746_, 3, v_postponed_3727_);
lean_ctor_set(v_reuseFailAlloc_3746_, 4, v_diag_3728_);
v___x_3744_ = v_reuseFailAlloc_3746_;
goto v_reusejp_3743_;
}
v_reusejp_3743_:
{
lean_object* v___x_3745_; 
v___x_3745_ = lean_st_ref_put(v_a_3316_, v___x_3744_);
goto v___jp_3691_;
}
}
}
}
}
}
}
}
v___jp_3650_:
{
lean_object* v___x_3651_; 
v___x_3651_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType(v_e_3314_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
if (lean_obj_tag(v___x_3651_) == 0)
{
lean_object* v_a_3652_; uint8_t v___x_3653_; 
v_a_3652_ = lean_ctor_get(v___x_3651_, 0);
v___x_3653_ = l_Lean_Expr_hasMVar(v_a_3652_);
if (v___x_3653_ == 0)
{
lean_object* v___x_3655_; uint8_t v_isShared_3656_; uint8_t v_isSharedCheck_3689_; 
lean_inc(v_a_3652_);
v_isSharedCheck_3689_ = !lean_is_exclusive(v___x_3651_);
if (v_isSharedCheck_3689_ == 0)
{
lean_object* v_unused_3690_; 
v_unused_3690_ = lean_ctor_get(v___x_3651_, 0);
lean_dec(v_unused_3690_);
v___x_3655_ = v___x_3651_;
v_isShared_3656_ = v_isSharedCheck_3689_;
goto v_resetjp_3654_;
}
else
{
lean_dec(v___x_3651_);
v___x_3655_ = lean_box(0);
v_isShared_3656_ = v_isSharedCheck_3689_;
goto v_resetjp_3654_;
}
v_resetjp_3654_:
{
lean_object* v___x_3657_; lean_object* v_cache_3658_; lean_object* v_mctx_3659_; lean_object* v_zetaDeltaFVarIds_3660_; lean_object* v_postponed_3661_; lean_object* v_diag_3662_; lean_object* v___x_3664_; uint8_t v_isShared_3665_; uint8_t v_isSharedCheck_3688_; 
v___x_3657_ = lean_st_ref_take(v_a_3316_);
v_cache_3658_ = lean_ctor_get(v___x_3657_, 1);
v_mctx_3659_ = lean_ctor_get(v___x_3657_, 0);
v_zetaDeltaFVarIds_3660_ = lean_ctor_get(v___x_3657_, 2);
v_postponed_3661_ = lean_ctor_get(v___x_3657_, 3);
v_diag_3662_ = lean_ctor_get(v___x_3657_, 4);
v_isSharedCheck_3688_ = !lean_is_exclusive(v___x_3657_);
if (v_isSharedCheck_3688_ == 0)
{
v___x_3664_ = v___x_3657_;
v_isShared_3665_ = v_isSharedCheck_3688_;
goto v_resetjp_3663_;
}
else
{
lean_inc(v_diag_3662_);
lean_inc(v_postponed_3661_);
lean_inc(v_zetaDeltaFVarIds_3660_);
lean_inc(v_cache_3658_);
lean_inc(v_mctx_3659_);
lean_dec(v___x_3657_);
v___x_3664_ = lean_box(0);
v_isShared_3665_ = v_isSharedCheck_3688_;
goto v_resetjp_3663_;
}
v_resetjp_3663_:
{
lean_object* v_inferType_3666_; lean_object* v_funInfo_3667_; lean_object* v_synthInstance_3668_; lean_object* v_whnf_3669_; lean_object* v_defEqTrans_3670_; lean_object* v_defEqPerm_3671_; lean_object* v_unfold_3672_; lean_object* v___x_3674_; uint8_t v_isShared_3675_; uint8_t v_isSharedCheck_3687_; 
v_inferType_3666_ = lean_ctor_get(v_cache_3658_, 0);
v_funInfo_3667_ = lean_ctor_get(v_cache_3658_, 1);
v_synthInstance_3668_ = lean_ctor_get(v_cache_3658_, 2);
v_whnf_3669_ = lean_ctor_get(v_cache_3658_, 3);
v_defEqTrans_3670_ = lean_ctor_get(v_cache_3658_, 4);
v_defEqPerm_3671_ = lean_ctor_get(v_cache_3658_, 5);
v_unfold_3672_ = lean_ctor_get(v_cache_3658_, 6);
v_isSharedCheck_3687_ = !lean_is_exclusive(v_cache_3658_);
if (v_isSharedCheck_3687_ == 0)
{
v___x_3674_ = v_cache_3658_;
v_isShared_3675_ = v_isSharedCheck_3687_;
goto v_resetjp_3673_;
}
else
{
lean_inc(v_unfold_3672_);
lean_inc(v_defEqPerm_3671_);
lean_inc(v_defEqTrans_3670_);
lean_inc(v_whnf_3669_);
lean_inc(v_synthInstance_3668_);
lean_inc(v_funInfo_3667_);
lean_inc(v_inferType_3666_);
lean_dec(v_cache_3658_);
v___x_3674_ = lean_box(0);
v_isShared_3675_ = v_isSharedCheck_3687_;
goto v_resetjp_3673_;
}
v_resetjp_3673_:
{
lean_object* v___x_3676_; lean_object* v___x_3678_; 
lean_inc(v_a_3652_);
v___x_3676_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1___redArg(v_inferType_3666_, v_a_3646_, v_a_3652_);
if (v_isShared_3675_ == 0)
{
lean_ctor_set(v___x_3674_, 0, v___x_3676_);
v___x_3678_ = v___x_3674_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3686_; 
v_reuseFailAlloc_3686_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3686_, 0, v___x_3676_);
lean_ctor_set(v_reuseFailAlloc_3686_, 1, v_funInfo_3667_);
lean_ctor_set(v_reuseFailAlloc_3686_, 2, v_synthInstance_3668_);
lean_ctor_set(v_reuseFailAlloc_3686_, 3, v_whnf_3669_);
lean_ctor_set(v_reuseFailAlloc_3686_, 4, v_defEqTrans_3670_);
lean_ctor_set(v_reuseFailAlloc_3686_, 5, v_defEqPerm_3671_);
lean_ctor_set(v_reuseFailAlloc_3686_, 6, v_unfold_3672_);
v___x_3678_ = v_reuseFailAlloc_3686_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
lean_object* v___x_3680_; 
if (v_isShared_3665_ == 0)
{
lean_ctor_set(v___x_3664_, 1, v___x_3678_);
v___x_3680_ = v___x_3664_;
goto v_reusejp_3679_;
}
else
{
lean_object* v_reuseFailAlloc_3685_; 
v_reuseFailAlloc_3685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3685_, 0, v_mctx_3659_);
lean_ctor_set(v_reuseFailAlloc_3685_, 1, v___x_3678_);
lean_ctor_set(v_reuseFailAlloc_3685_, 2, v_zetaDeltaFVarIds_3660_);
lean_ctor_set(v_reuseFailAlloc_3685_, 3, v_postponed_3661_);
lean_ctor_set(v_reuseFailAlloc_3685_, 4, v_diag_3662_);
v___x_3680_ = v_reuseFailAlloc_3685_;
goto v_reusejp_3679_;
}
v_reusejp_3679_:
{
lean_object* v___x_3681_; lean_object* v___x_3683_; 
v___x_3681_ = lean_st_ref_put(v_a_3316_, v___x_3680_);
if (v_isShared_3656_ == 0)
{
v___x_3683_ = v___x_3655_;
goto v_reusejp_3682_;
}
else
{
lean_object* v_reuseFailAlloc_3684_; 
v_reuseFailAlloc_3684_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3684_, 0, v_a_3652_);
v___x_3683_ = v_reuseFailAlloc_3684_;
goto v_reusejp_3682_;
}
v_reusejp_3682_:
{
return v___x_3683_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_3646_);
return v___x_3651_;
}
}
else
{
lean_dec(v_a_3646_);
return v___x_3651_;
}
}
v___jp_3691_:
{
lean_object* v_toCold_3692_; lean_object* v_cancelTk_x3f_3693_; 
v_toCold_3692_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3693_ = lean_ctor_get(v_toCold_3692_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3693_) == 1)
{
lean_object* v_val_3694_; uint8_t v___x_3695_; 
v_val_3694_ = lean_ctor_get(v_cancelTk_x3f_3693_, 0);
v___x_3695_ = l_IO_CancelToken_isSet(v_val_3694_);
if (v___x_3695_ == 0)
{
goto v___jp_3650_;
}
else
{
lean_object* v___x_3696_; lean_object* v_a_3697_; lean_object* v___x_3699_; uint8_t v_isShared_3700_; uint8_t v_isSharedCheck_3704_; 
lean_dec(v_a_3646_);
lean_dec_ref_known(v_e_3314_, 3);
v___x_3696_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3697_ = lean_ctor_get(v___x_3696_, 0);
v_isSharedCheck_3704_ = !lean_is_exclusive(v___x_3696_);
if (v_isSharedCheck_3704_ == 0)
{
v___x_3699_ = v___x_3696_;
v_isShared_3700_ = v_isSharedCheck_3704_;
goto v_resetjp_3698_;
}
else
{
lean_inc(v_a_3697_);
lean_dec(v___x_3696_);
v___x_3699_ = lean_box(0);
v_isShared_3700_ = v_isSharedCheck_3704_;
goto v_resetjp_3698_;
}
v_resetjp_3698_:
{
lean_object* v___x_3702_; 
if (v_isShared_3700_ == 0)
{
v___x_3702_ = v___x_3699_;
goto v_reusejp_3701_;
}
else
{
lean_object* v_reuseFailAlloc_3703_; 
v_reuseFailAlloc_3703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3703_, 0, v_a_3697_);
v___x_3702_ = v_reuseFailAlloc_3703_;
goto v_reusejp_3701_;
}
v_reusejp_3701_:
{
return v___x_3702_;
}
}
}
}
else
{
goto v___jp_3650_;
}
}
}
}
else
{
lean_object* v_a_3752_; lean_object* v___x_3754_; uint8_t v_isShared_3755_; uint8_t v_isSharedCheck_3759_; 
lean_dec_ref_known(v_e_3314_, 3);
v_a_3752_ = lean_ctor_get(v___x_3645_, 0);
v_isSharedCheck_3759_ = !lean_is_exclusive(v___x_3645_);
if (v_isSharedCheck_3759_ == 0)
{
v___x_3754_ = v___x_3645_;
v_isShared_3755_ = v_isSharedCheck_3759_;
goto v_resetjp_3753_;
}
else
{
lean_inc(v_a_3752_);
lean_dec(v___x_3645_);
v___x_3754_ = lean_box(0);
v_isShared_3755_ = v_isSharedCheck_3759_;
goto v_resetjp_3753_;
}
v_resetjp_3753_:
{
lean_object* v___x_3757_; 
if (v_isShared_3755_ == 0)
{
v___x_3757_ = v___x_3754_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3758_; 
v_reuseFailAlloc_3758_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3758_, 0, v_a_3752_);
v___x_3757_ = v_reuseFailAlloc_3758_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
return v___x_3757_;
}
}
}
}
else
{
goto v___jp_3320_;
}
}
}
case 9:
{
lean_object* v_a_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; 
v_a_3760_ = lean_ctor_get(v_e_3314_, 0);
lean_inc_ref(v_a_3760_);
lean_dec_ref_known(v_e_3314_, 1);
v___x_3761_ = l_Lean_Literal_type(v_a_3760_);
lean_dec_ref(v_a_3760_);
v___x_3762_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3762_, 0, v___x_3761_);
return v___x_3762_;
}
case 10:
{
lean_object* v_expr_3763_; 
v_expr_3763_ = lean_ctor_get(v_e_3314_, 1);
lean_inc_ref(v_expr_3763_);
lean_dec_ref_known(v_e_3314_, 2);
v_e_3314_ = v_expr_3763_;
goto _start;
}
case 11:
{
lean_object* v_typeName_3765_; lean_object* v_idx_3766_; lean_object* v_struct_3767_; uint8_t v_cacheInferType_3784_; 
v_typeName_3765_ = lean_ctor_get(v_e_3314_, 0);
lean_inc(v_typeName_3765_);
v_idx_3766_ = lean_ctor_get(v_e_3314_, 1);
lean_inc(v_idx_3766_);
v_struct_3767_ = lean_ctor_get(v_e_3314_, 2);
lean_inc_ref(v_struct_3767_);
v_cacheInferType_3784_ = lean_ctor_get_uint8(v_a_3315_, sizeof(void*)*7 + 3);
if (v_cacheInferType_3784_ == 0)
{
lean_dec_ref_known(v_e_3314_, 3);
goto v___jp_3768_;
}
else
{
uint8_t v___x_3785_; 
v___x_3785_ = l_Lean_Expr_hasMVar(v_e_3314_);
if (v___x_3785_ == 0)
{
lean_object* v___x_3786_; 
v___x_3786_ = l_Lean_Meta_mkExprConfigCacheKey___redArg(v_e_3314_, v_a_3315_);
if (lean_obj_tag(v___x_3786_) == 0)
{
lean_object* v_a_3787_; lean_object* v___x_3789_; uint8_t v_isShared_3790_; uint8_t v_isSharedCheck_3892_; 
v_a_3787_ = lean_ctor_get(v___x_3786_, 0);
v_isSharedCheck_3892_ = !lean_is_exclusive(v___x_3786_);
if (v_isSharedCheck_3892_ == 0)
{
v___x_3789_ = v___x_3786_;
v_isShared_3790_ = v_isSharedCheck_3892_;
goto v_resetjp_3788_;
}
else
{
lean_inc(v_a_3787_);
lean_dec(v___x_3786_);
v___x_3789_ = lean_box(0);
v_isShared_3790_ = v_isSharedCheck_3892_;
goto v_resetjp_3788_;
}
v_resetjp_3788_:
{
lean_object* v___x_3846_; lean_object* v_cache_3847_; lean_object* v_inferType_3848_; lean_object* v___x_3849_; 
v___x_3846_ = lean_st_ref_get(v_a_3316_);
v_cache_3847_ = lean_ctor_get(v___x_3846_, 1);
lean_inc_ref(v_cache_3847_);
lean_dec(v___x_3846_);
v_inferType_3848_ = lean_ctor_get(v_cache_3847_, 0);
lean_inc_ref(v_inferType_3848_);
lean_dec_ref(v_cache_3847_);
v___x_3849_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(v_inferType_3848_, v_a_3787_);
if (lean_obj_tag(v___x_3849_) == 0)
{
lean_dec_ref(v_inferType_3848_);
lean_del_object(v___x_3789_);
goto v___jp_3832_;
}
else
{
lean_object* v_val_3850_; lean_object* v_fst_3851_; lean_object* v_snd_3852_; lean_object* v_expr_3853_; uint64_t v_configKey_3854_; lean_object* v_expr_3855_; uint64_t v_configKey_3856_; uint8_t v___x_3857_; 
v_val_3850_ = lean_ctor_get(v___x_3849_, 0);
lean_inc(v_val_3850_);
lean_dec_ref_known(v___x_3849_, 1);
v_fst_3851_ = lean_ctor_get(v_val_3850_, 0);
lean_inc(v_fst_3851_);
v_snd_3852_ = lean_ctor_get(v_val_3850_, 1);
lean_inc(v_snd_3852_);
lean_dec(v_val_3850_);
v_expr_3853_ = lean_ctor_get(v_a_3787_, 0);
v_configKey_3854_ = lean_ctor_get_uint64(v_a_3787_, sizeof(void*)*1);
v_expr_3855_ = lean_ctor_get(v_fst_3851_, 0);
lean_inc_ref(v_expr_3855_);
v_configKey_3856_ = lean_ctor_get_uint64(v_fst_3851_, sizeof(void*)*1);
lean_dec(v_fst_3851_);
v___x_3857_ = lean_uint64_dec_eq(v_configKey_3854_, v_configKey_3856_);
if (v___x_3857_ == 0)
{
lean_dec_ref(v_expr_3855_);
lean_dec(v_snd_3852_);
lean_dec_ref(v_inferType_3848_);
lean_del_object(v___x_3789_);
goto v___jp_3832_;
}
else
{
size_t v___x_3858_; uint8_t v___x_3859_; 
v___x_3858_ = ((size_t)64ULL);
v___x_3859_ = lean_expr_equal_budgeted(v_expr_3853_, v_expr_3855_, v___x_3858_);
lean_dec_ref(v_expr_3855_);
switch(v___x_3859_)
{
case 0:
{
lean_dec(v_snd_3852_);
lean_dec_ref(v_inferType_3848_);
lean_del_object(v___x_3789_);
goto v___jp_3832_;
}
case 1:
{
lean_object* v___x_3861_; 
lean_dec_ref(v_inferType_3848_);
lean_dec(v_a_3787_);
lean_dec_ref(v_struct_3767_);
lean_dec(v_idx_3766_);
lean_dec(v_typeName_3765_);
if (v_isShared_3790_ == 0)
{
lean_ctor_set(v___x_3789_, 0, v_snd_3852_);
v___x_3861_ = v___x_3789_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_snd_3852_);
v___x_3861_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
return v___x_3861_;
}
}
default: 
{
lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v_cache_3865_; lean_object* v_mctx_3866_; lean_object* v_zetaDeltaFVarIds_3867_; lean_object* v_postponed_3868_; lean_object* v_diag_3869_; lean_object* v___x_3871_; uint8_t v_isShared_3872_; uint8_t v_isSharedCheck_3891_; 
lean_dec(v_snd_3852_);
lean_del_object(v___x_3789_);
v___x_3863_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(v_inferType_3848_, v_a_3787_);
v___x_3864_ = lean_st_ref_take(v_a_3316_);
v_cache_3865_ = lean_ctor_get(v___x_3864_, 1);
v_mctx_3866_ = lean_ctor_get(v___x_3864_, 0);
v_zetaDeltaFVarIds_3867_ = lean_ctor_get(v___x_3864_, 2);
v_postponed_3868_ = lean_ctor_get(v___x_3864_, 3);
v_diag_3869_ = lean_ctor_get(v___x_3864_, 4);
v_isSharedCheck_3891_ = !lean_is_exclusive(v___x_3864_);
if (v_isSharedCheck_3891_ == 0)
{
v___x_3871_ = v___x_3864_;
v_isShared_3872_ = v_isSharedCheck_3891_;
goto v_resetjp_3870_;
}
else
{
lean_inc(v_diag_3869_);
lean_inc(v_postponed_3868_);
lean_inc(v_zetaDeltaFVarIds_3867_);
lean_inc(v_cache_3865_);
lean_inc(v_mctx_3866_);
lean_dec(v___x_3864_);
v___x_3871_ = lean_box(0);
v_isShared_3872_ = v_isSharedCheck_3891_;
goto v_resetjp_3870_;
}
v_resetjp_3870_:
{
lean_object* v_funInfo_3873_; lean_object* v_synthInstance_3874_; lean_object* v_whnf_3875_; lean_object* v_defEqTrans_3876_; lean_object* v_defEqPerm_3877_; lean_object* v_unfold_3878_; lean_object* v___x_3880_; uint8_t v_isShared_3881_; uint8_t v_isSharedCheck_3889_; 
v_funInfo_3873_ = lean_ctor_get(v_cache_3865_, 1);
v_synthInstance_3874_ = lean_ctor_get(v_cache_3865_, 2);
v_whnf_3875_ = lean_ctor_get(v_cache_3865_, 3);
v_defEqTrans_3876_ = lean_ctor_get(v_cache_3865_, 4);
v_defEqPerm_3877_ = lean_ctor_get(v_cache_3865_, 5);
v_unfold_3878_ = lean_ctor_get(v_cache_3865_, 6);
v_isSharedCheck_3889_ = !lean_is_exclusive(v_cache_3865_);
if (v_isSharedCheck_3889_ == 0)
{
lean_object* v_unused_3890_; 
v_unused_3890_ = lean_ctor_get(v_cache_3865_, 0);
lean_dec(v_unused_3890_);
v___x_3880_ = v_cache_3865_;
v_isShared_3881_ = v_isSharedCheck_3889_;
goto v_resetjp_3879_;
}
else
{
lean_inc(v_unfold_3878_);
lean_inc(v_defEqPerm_3877_);
lean_inc(v_defEqTrans_3876_);
lean_inc(v_whnf_3875_);
lean_inc(v_synthInstance_3874_);
lean_inc(v_funInfo_3873_);
lean_dec(v_cache_3865_);
v___x_3880_ = lean_box(0);
v_isShared_3881_ = v_isSharedCheck_3889_;
goto v_resetjp_3879_;
}
v_resetjp_3879_:
{
lean_object* v___x_3883_; 
if (v_isShared_3881_ == 0)
{
lean_ctor_set(v___x_3880_, 0, v___x_3863_);
v___x_3883_ = v___x_3880_;
goto v_reusejp_3882_;
}
else
{
lean_object* v_reuseFailAlloc_3888_; 
v_reuseFailAlloc_3888_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3888_, 0, v___x_3863_);
lean_ctor_set(v_reuseFailAlloc_3888_, 1, v_funInfo_3873_);
lean_ctor_set(v_reuseFailAlloc_3888_, 2, v_synthInstance_3874_);
lean_ctor_set(v_reuseFailAlloc_3888_, 3, v_whnf_3875_);
lean_ctor_set(v_reuseFailAlloc_3888_, 4, v_defEqTrans_3876_);
lean_ctor_set(v_reuseFailAlloc_3888_, 5, v_defEqPerm_3877_);
lean_ctor_set(v_reuseFailAlloc_3888_, 6, v_unfold_3878_);
v___x_3883_ = v_reuseFailAlloc_3888_;
goto v_reusejp_3882_;
}
v_reusejp_3882_:
{
lean_object* v___x_3885_; 
if (v_isShared_3872_ == 0)
{
lean_ctor_set(v___x_3871_, 1, v___x_3883_);
v___x_3885_ = v___x_3871_;
goto v_reusejp_3884_;
}
else
{
lean_object* v_reuseFailAlloc_3887_; 
v_reuseFailAlloc_3887_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3887_, 0, v_mctx_3866_);
lean_ctor_set(v_reuseFailAlloc_3887_, 1, v___x_3883_);
lean_ctor_set(v_reuseFailAlloc_3887_, 2, v_zetaDeltaFVarIds_3867_);
lean_ctor_set(v_reuseFailAlloc_3887_, 3, v_postponed_3868_);
lean_ctor_set(v_reuseFailAlloc_3887_, 4, v_diag_3869_);
v___x_3885_ = v_reuseFailAlloc_3887_;
goto v_reusejp_3884_;
}
v_reusejp_3884_:
{
lean_object* v___x_3886_; 
v___x_3886_ = lean_st_ref_put(v_a_3316_, v___x_3885_);
goto v___jp_3832_;
}
}
}
}
}
}
}
}
v___jp_3791_:
{
lean_object* v___x_3792_; 
v___x_3792_ = l_Lean_Meta_inferProjType(v_typeName_3765_, v_idx_3766_, v_struct_3767_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
if (lean_obj_tag(v___x_3792_) == 0)
{
lean_object* v_a_3793_; uint8_t v___x_3794_; 
v_a_3793_ = lean_ctor_get(v___x_3792_, 0);
v___x_3794_ = l_Lean_Expr_hasMVar(v_a_3793_);
if (v___x_3794_ == 0)
{
lean_object* v___x_3796_; uint8_t v_isShared_3797_; uint8_t v_isSharedCheck_3830_; 
lean_inc(v_a_3793_);
v_isSharedCheck_3830_ = !lean_is_exclusive(v___x_3792_);
if (v_isSharedCheck_3830_ == 0)
{
lean_object* v_unused_3831_; 
v_unused_3831_ = lean_ctor_get(v___x_3792_, 0);
lean_dec(v_unused_3831_);
v___x_3796_ = v___x_3792_;
v_isShared_3797_ = v_isSharedCheck_3830_;
goto v_resetjp_3795_;
}
else
{
lean_dec(v___x_3792_);
v___x_3796_ = lean_box(0);
v_isShared_3797_ = v_isSharedCheck_3830_;
goto v_resetjp_3795_;
}
v_resetjp_3795_:
{
lean_object* v___x_3798_; lean_object* v_cache_3799_; lean_object* v_mctx_3800_; lean_object* v_zetaDeltaFVarIds_3801_; lean_object* v_postponed_3802_; lean_object* v_diag_3803_; lean_object* v___x_3805_; uint8_t v_isShared_3806_; uint8_t v_isSharedCheck_3829_; 
v___x_3798_ = lean_st_ref_take(v_a_3316_);
v_cache_3799_ = lean_ctor_get(v___x_3798_, 1);
v_mctx_3800_ = lean_ctor_get(v___x_3798_, 0);
v_zetaDeltaFVarIds_3801_ = lean_ctor_get(v___x_3798_, 2);
v_postponed_3802_ = lean_ctor_get(v___x_3798_, 3);
v_diag_3803_ = lean_ctor_get(v___x_3798_, 4);
v_isSharedCheck_3829_ = !lean_is_exclusive(v___x_3798_);
if (v_isSharedCheck_3829_ == 0)
{
v___x_3805_ = v___x_3798_;
v_isShared_3806_ = v_isSharedCheck_3829_;
goto v_resetjp_3804_;
}
else
{
lean_inc(v_diag_3803_);
lean_inc(v_postponed_3802_);
lean_inc(v_zetaDeltaFVarIds_3801_);
lean_inc(v_cache_3799_);
lean_inc(v_mctx_3800_);
lean_dec(v___x_3798_);
v___x_3805_ = lean_box(0);
v_isShared_3806_ = v_isSharedCheck_3829_;
goto v_resetjp_3804_;
}
v_resetjp_3804_:
{
lean_object* v_inferType_3807_; lean_object* v_funInfo_3808_; lean_object* v_synthInstance_3809_; lean_object* v_whnf_3810_; lean_object* v_defEqTrans_3811_; lean_object* v_defEqPerm_3812_; lean_object* v_unfold_3813_; lean_object* v___x_3815_; uint8_t v_isShared_3816_; uint8_t v_isSharedCheck_3828_; 
v_inferType_3807_ = lean_ctor_get(v_cache_3799_, 0);
v_funInfo_3808_ = lean_ctor_get(v_cache_3799_, 1);
v_synthInstance_3809_ = lean_ctor_get(v_cache_3799_, 2);
v_whnf_3810_ = lean_ctor_get(v_cache_3799_, 3);
v_defEqTrans_3811_ = lean_ctor_get(v_cache_3799_, 4);
v_defEqPerm_3812_ = lean_ctor_get(v_cache_3799_, 5);
v_unfold_3813_ = lean_ctor_get(v_cache_3799_, 6);
v_isSharedCheck_3828_ = !lean_is_exclusive(v_cache_3799_);
if (v_isSharedCheck_3828_ == 0)
{
v___x_3815_ = v_cache_3799_;
v_isShared_3816_ = v_isSharedCheck_3828_;
goto v_resetjp_3814_;
}
else
{
lean_inc(v_unfold_3813_);
lean_inc(v_defEqPerm_3812_);
lean_inc(v_defEqTrans_3811_);
lean_inc(v_whnf_3810_);
lean_inc(v_synthInstance_3809_);
lean_inc(v_funInfo_3808_);
lean_inc(v_inferType_3807_);
lean_dec(v_cache_3799_);
v___x_3815_ = lean_box(0);
v_isShared_3816_ = v_isSharedCheck_3828_;
goto v_resetjp_3814_;
}
v_resetjp_3814_:
{
lean_object* v___x_3817_; lean_object* v___x_3819_; 
lean_inc(v_a_3793_);
v___x_3817_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1___redArg(v_inferType_3807_, v_a_3787_, v_a_3793_);
if (v_isShared_3816_ == 0)
{
lean_ctor_set(v___x_3815_, 0, v___x_3817_);
v___x_3819_ = v___x_3815_;
goto v_reusejp_3818_;
}
else
{
lean_object* v_reuseFailAlloc_3827_; 
v_reuseFailAlloc_3827_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3827_, 0, v___x_3817_);
lean_ctor_set(v_reuseFailAlloc_3827_, 1, v_funInfo_3808_);
lean_ctor_set(v_reuseFailAlloc_3827_, 2, v_synthInstance_3809_);
lean_ctor_set(v_reuseFailAlloc_3827_, 3, v_whnf_3810_);
lean_ctor_set(v_reuseFailAlloc_3827_, 4, v_defEqTrans_3811_);
lean_ctor_set(v_reuseFailAlloc_3827_, 5, v_defEqPerm_3812_);
lean_ctor_set(v_reuseFailAlloc_3827_, 6, v_unfold_3813_);
v___x_3819_ = v_reuseFailAlloc_3827_;
goto v_reusejp_3818_;
}
v_reusejp_3818_:
{
lean_object* v___x_3821_; 
if (v_isShared_3806_ == 0)
{
lean_ctor_set(v___x_3805_, 1, v___x_3819_);
v___x_3821_ = v___x_3805_;
goto v_reusejp_3820_;
}
else
{
lean_object* v_reuseFailAlloc_3826_; 
v_reuseFailAlloc_3826_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3826_, 0, v_mctx_3800_);
lean_ctor_set(v_reuseFailAlloc_3826_, 1, v___x_3819_);
lean_ctor_set(v_reuseFailAlloc_3826_, 2, v_zetaDeltaFVarIds_3801_);
lean_ctor_set(v_reuseFailAlloc_3826_, 3, v_postponed_3802_);
lean_ctor_set(v_reuseFailAlloc_3826_, 4, v_diag_3803_);
v___x_3821_ = v_reuseFailAlloc_3826_;
goto v_reusejp_3820_;
}
v_reusejp_3820_:
{
lean_object* v___x_3822_; lean_object* v___x_3824_; 
v___x_3822_ = lean_st_ref_put(v_a_3316_, v___x_3821_);
if (v_isShared_3797_ == 0)
{
v___x_3824_ = v___x_3796_;
goto v_reusejp_3823_;
}
else
{
lean_object* v_reuseFailAlloc_3825_; 
v_reuseFailAlloc_3825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3825_, 0, v_a_3793_);
v___x_3824_ = v_reuseFailAlloc_3825_;
goto v_reusejp_3823_;
}
v_reusejp_3823_:
{
return v___x_3824_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_3787_);
return v___x_3792_;
}
}
else
{
lean_dec(v_a_3787_);
return v___x_3792_;
}
}
v___jp_3832_:
{
lean_object* v_toCold_3833_; lean_object* v_cancelTk_x3f_3834_; 
v_toCold_3833_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3834_ = lean_ctor_get(v_toCold_3833_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3834_) == 1)
{
lean_object* v_val_3835_; uint8_t v___x_3836_; 
v_val_3835_ = lean_ctor_get(v_cancelTk_x3f_3834_, 0);
v___x_3836_ = l_IO_CancelToken_isSet(v_val_3835_);
if (v___x_3836_ == 0)
{
goto v___jp_3791_;
}
else
{
lean_object* v___x_3837_; lean_object* v_a_3838_; lean_object* v___x_3840_; uint8_t v_isShared_3841_; uint8_t v_isSharedCheck_3845_; 
lean_dec(v_a_3787_);
lean_dec_ref(v_struct_3767_);
lean_dec(v_idx_3766_);
lean_dec(v_typeName_3765_);
v___x_3837_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3838_ = lean_ctor_get(v___x_3837_, 0);
v_isSharedCheck_3845_ = !lean_is_exclusive(v___x_3837_);
if (v_isSharedCheck_3845_ == 0)
{
v___x_3840_ = v___x_3837_;
v_isShared_3841_ = v_isSharedCheck_3845_;
goto v_resetjp_3839_;
}
else
{
lean_inc(v_a_3838_);
lean_dec(v___x_3837_);
v___x_3840_ = lean_box(0);
v_isShared_3841_ = v_isSharedCheck_3845_;
goto v_resetjp_3839_;
}
v_resetjp_3839_:
{
lean_object* v___x_3843_; 
if (v_isShared_3841_ == 0)
{
v___x_3843_ = v___x_3840_;
goto v_reusejp_3842_;
}
else
{
lean_object* v_reuseFailAlloc_3844_; 
v_reuseFailAlloc_3844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3844_, 0, v_a_3838_);
v___x_3843_ = v_reuseFailAlloc_3844_;
goto v_reusejp_3842_;
}
v_reusejp_3842_:
{
return v___x_3843_;
}
}
}
}
else
{
goto v___jp_3791_;
}
}
}
}
else
{
lean_object* v_a_3893_; lean_object* v___x_3895_; uint8_t v_isShared_3896_; uint8_t v_isSharedCheck_3900_; 
lean_dec_ref(v_struct_3767_);
lean_dec(v_idx_3766_);
lean_dec(v_typeName_3765_);
v_a_3893_ = lean_ctor_get(v___x_3786_, 0);
v_isSharedCheck_3900_ = !lean_is_exclusive(v___x_3786_);
if (v_isSharedCheck_3900_ == 0)
{
v___x_3895_ = v___x_3786_;
v_isShared_3896_ = v_isSharedCheck_3900_;
goto v_resetjp_3894_;
}
else
{
lean_inc(v_a_3893_);
lean_dec(v___x_3786_);
v___x_3895_ = lean_box(0);
v_isShared_3896_ = v_isSharedCheck_3900_;
goto v_resetjp_3894_;
}
v_resetjp_3894_:
{
lean_object* v___x_3898_; 
if (v_isShared_3896_ == 0)
{
v___x_3898_ = v___x_3895_;
goto v_reusejp_3897_;
}
else
{
lean_object* v_reuseFailAlloc_3899_; 
v_reuseFailAlloc_3899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3899_, 0, v_a_3893_);
v___x_3898_ = v_reuseFailAlloc_3899_;
goto v_reusejp_3897_;
}
v_reusejp_3897_:
{
return v___x_3898_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3314_, 3);
goto v___jp_3768_;
}
}
v___jp_3768_:
{
lean_object* v_toCold_3769_; lean_object* v_cancelTk_x3f_3770_; 
v_toCold_3769_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3770_ = lean_ctor_get(v_toCold_3769_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3770_) == 1)
{
lean_object* v_val_3771_; uint8_t v___x_3772_; 
v_val_3771_ = lean_ctor_get(v_cancelTk_x3f_3770_, 0);
v___x_3772_ = l_IO_CancelToken_isSet(v_val_3771_);
if (v___x_3772_ == 0)
{
lean_object* v___x_3773_; 
v___x_3773_ = l_Lean_Meta_inferProjType(v_typeName_3765_, v_idx_3766_, v_struct_3767_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3773_;
}
else
{
lean_object* v___x_3774_; lean_object* v_a_3775_; lean_object* v___x_3777_; uint8_t v_isShared_3778_; uint8_t v_isSharedCheck_3782_; 
lean_dec_ref(v_struct_3767_);
lean_dec(v_idx_3766_);
lean_dec(v_typeName_3765_);
v___x_3774_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3775_ = lean_ctor_get(v___x_3774_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v___x_3774_);
if (v_isSharedCheck_3782_ == 0)
{
v___x_3777_ = v___x_3774_;
v_isShared_3778_ = v_isSharedCheck_3782_;
goto v_resetjp_3776_;
}
else
{
lean_inc(v_a_3775_);
lean_dec(v___x_3774_);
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
else
{
lean_object* v___x_3783_; 
v___x_3783_ = l_Lean_Meta_inferProjType(v_typeName_3765_, v_idx_3766_, v_struct_3767_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3783_;
}
}
}
default: 
{
uint8_t v_cacheInferType_3901_; 
v_cacheInferType_3901_ = lean_ctor_get_uint8(v_a_3315_, sizeof(void*)*7 + 3);
if (v_cacheInferType_3901_ == 0)
{
goto v___jp_3336_;
}
else
{
uint8_t v___x_3902_; 
v___x_3902_ = l_Lean_Expr_hasMVar(v_e_3314_);
if (v___x_3902_ == 0)
{
lean_object* v___x_3903_; 
lean_inc_ref(v_e_3314_);
v___x_3903_ = l_Lean_Meta_mkExprConfigCacheKey___redArg(v_e_3314_, v_a_3315_);
if (lean_obj_tag(v___x_3903_) == 0)
{
lean_object* v_a_3904_; lean_object* v___x_3906_; uint8_t v_isShared_3907_; uint8_t v_isSharedCheck_4009_; 
v_a_3904_ = lean_ctor_get(v___x_3903_, 0);
v_isSharedCheck_4009_ = !lean_is_exclusive(v___x_3903_);
if (v_isSharedCheck_4009_ == 0)
{
v___x_3906_ = v___x_3903_;
v_isShared_3907_ = v_isSharedCheck_4009_;
goto v_resetjp_3905_;
}
else
{
lean_inc(v_a_3904_);
lean_dec(v___x_3903_);
v___x_3906_ = lean_box(0);
v_isShared_3907_ = v_isSharedCheck_4009_;
goto v_resetjp_3905_;
}
v_resetjp_3905_:
{
lean_object* v___x_3963_; lean_object* v_cache_3964_; lean_object* v_inferType_3965_; lean_object* v___x_3966_; 
v___x_3963_ = lean_st_ref_get(v_a_3316_);
v_cache_3964_ = lean_ctor_get(v___x_3963_, 1);
lean_inc_ref(v_cache_3964_);
lean_dec(v___x_3963_);
v_inferType_3965_ = lean_ctor_get(v_cache_3964_, 0);
lean_inc_ref(v_inferType_3965_);
lean_dec_ref(v_cache_3964_);
v___x_3966_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(v_inferType_3965_, v_a_3904_);
if (lean_obj_tag(v___x_3966_) == 0)
{
lean_dec_ref(v_inferType_3965_);
lean_del_object(v___x_3906_);
goto v___jp_3949_;
}
else
{
lean_object* v_val_3967_; lean_object* v_fst_3968_; lean_object* v_snd_3969_; lean_object* v_expr_3970_; uint64_t v_configKey_3971_; lean_object* v_expr_3972_; uint64_t v_configKey_3973_; uint8_t v___x_3974_; 
v_val_3967_ = lean_ctor_get(v___x_3966_, 0);
lean_inc(v_val_3967_);
lean_dec_ref_known(v___x_3966_, 1);
v_fst_3968_ = lean_ctor_get(v_val_3967_, 0);
lean_inc(v_fst_3968_);
v_snd_3969_ = lean_ctor_get(v_val_3967_, 1);
lean_inc(v_snd_3969_);
lean_dec(v_val_3967_);
v_expr_3970_ = lean_ctor_get(v_a_3904_, 0);
v_configKey_3971_ = lean_ctor_get_uint64(v_a_3904_, sizeof(void*)*1);
v_expr_3972_ = lean_ctor_get(v_fst_3968_, 0);
lean_inc_ref(v_expr_3972_);
v_configKey_3973_ = lean_ctor_get_uint64(v_fst_3968_, sizeof(void*)*1);
lean_dec(v_fst_3968_);
v___x_3974_ = lean_uint64_dec_eq(v_configKey_3971_, v_configKey_3973_);
if (v___x_3974_ == 0)
{
lean_dec_ref(v_expr_3972_);
lean_dec(v_snd_3969_);
lean_dec_ref(v_inferType_3965_);
lean_del_object(v___x_3906_);
goto v___jp_3949_;
}
else
{
size_t v___x_3975_; uint8_t v___x_3976_; 
v___x_3975_ = ((size_t)64ULL);
v___x_3976_ = lean_expr_equal_budgeted(v_expr_3970_, v_expr_3972_, v___x_3975_);
lean_dec_ref(v_expr_3972_);
switch(v___x_3976_)
{
case 0:
{
lean_dec(v_snd_3969_);
lean_dec_ref(v_inferType_3965_);
lean_del_object(v___x_3906_);
goto v___jp_3949_;
}
case 1:
{
lean_object* v___x_3978_; 
lean_dec_ref(v_inferType_3965_);
lean_dec(v_a_3904_);
lean_dec_ref(v_e_3314_);
if (v_isShared_3907_ == 0)
{
lean_ctor_set(v___x_3906_, 0, v_snd_3969_);
v___x_3978_ = v___x_3906_;
goto v_reusejp_3977_;
}
else
{
lean_object* v_reuseFailAlloc_3979_; 
v_reuseFailAlloc_3979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3979_, 0, v_snd_3969_);
v___x_3978_ = v_reuseFailAlloc_3979_;
goto v_reusejp_3977_;
}
v_reusejp_3977_:
{
return v___x_3978_;
}
}
default: 
{
lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v_cache_3982_; lean_object* v_mctx_3983_; lean_object* v_zetaDeltaFVarIds_3984_; lean_object* v_postponed_3985_; lean_object* v_diag_3986_; lean_object* v___x_3988_; uint8_t v_isShared_3989_; uint8_t v_isSharedCheck_4008_; 
lean_dec(v_snd_3969_);
lean_del_object(v___x_3906_);
v___x_3980_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(v_inferType_3965_, v_a_3904_);
v___x_3981_ = lean_st_ref_take(v_a_3316_);
v_cache_3982_ = lean_ctor_get(v___x_3981_, 1);
v_mctx_3983_ = lean_ctor_get(v___x_3981_, 0);
v_zetaDeltaFVarIds_3984_ = lean_ctor_get(v___x_3981_, 2);
v_postponed_3985_ = lean_ctor_get(v___x_3981_, 3);
v_diag_3986_ = lean_ctor_get(v___x_3981_, 4);
v_isSharedCheck_4008_ = !lean_is_exclusive(v___x_3981_);
if (v_isSharedCheck_4008_ == 0)
{
v___x_3988_ = v___x_3981_;
v_isShared_3989_ = v_isSharedCheck_4008_;
goto v_resetjp_3987_;
}
else
{
lean_inc(v_diag_3986_);
lean_inc(v_postponed_3985_);
lean_inc(v_zetaDeltaFVarIds_3984_);
lean_inc(v_cache_3982_);
lean_inc(v_mctx_3983_);
lean_dec(v___x_3981_);
v___x_3988_ = lean_box(0);
v_isShared_3989_ = v_isSharedCheck_4008_;
goto v_resetjp_3987_;
}
v_resetjp_3987_:
{
lean_object* v_funInfo_3990_; lean_object* v_synthInstance_3991_; lean_object* v_whnf_3992_; lean_object* v_defEqTrans_3993_; lean_object* v_defEqPerm_3994_; lean_object* v_unfold_3995_; lean_object* v___x_3997_; uint8_t v_isShared_3998_; uint8_t v_isSharedCheck_4006_; 
v_funInfo_3990_ = lean_ctor_get(v_cache_3982_, 1);
v_synthInstance_3991_ = lean_ctor_get(v_cache_3982_, 2);
v_whnf_3992_ = lean_ctor_get(v_cache_3982_, 3);
v_defEqTrans_3993_ = lean_ctor_get(v_cache_3982_, 4);
v_defEqPerm_3994_ = lean_ctor_get(v_cache_3982_, 5);
v_unfold_3995_ = lean_ctor_get(v_cache_3982_, 6);
v_isSharedCheck_4006_ = !lean_is_exclusive(v_cache_3982_);
if (v_isSharedCheck_4006_ == 0)
{
lean_object* v_unused_4007_; 
v_unused_4007_ = lean_ctor_get(v_cache_3982_, 0);
lean_dec(v_unused_4007_);
v___x_3997_ = v_cache_3982_;
v_isShared_3998_ = v_isSharedCheck_4006_;
goto v_resetjp_3996_;
}
else
{
lean_inc(v_unfold_3995_);
lean_inc(v_defEqPerm_3994_);
lean_inc(v_defEqTrans_3993_);
lean_inc(v_whnf_3992_);
lean_inc(v_synthInstance_3991_);
lean_inc(v_funInfo_3990_);
lean_dec(v_cache_3982_);
v___x_3997_ = lean_box(0);
v_isShared_3998_ = v_isSharedCheck_4006_;
goto v_resetjp_3996_;
}
v_resetjp_3996_:
{
lean_object* v___x_4000_; 
if (v_isShared_3998_ == 0)
{
lean_ctor_set(v___x_3997_, 0, v___x_3980_);
v___x_4000_ = v___x_3997_;
goto v_reusejp_3999_;
}
else
{
lean_object* v_reuseFailAlloc_4005_; 
v_reuseFailAlloc_4005_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4005_, 0, v___x_3980_);
lean_ctor_set(v_reuseFailAlloc_4005_, 1, v_funInfo_3990_);
lean_ctor_set(v_reuseFailAlloc_4005_, 2, v_synthInstance_3991_);
lean_ctor_set(v_reuseFailAlloc_4005_, 3, v_whnf_3992_);
lean_ctor_set(v_reuseFailAlloc_4005_, 4, v_defEqTrans_3993_);
lean_ctor_set(v_reuseFailAlloc_4005_, 5, v_defEqPerm_3994_);
lean_ctor_set(v_reuseFailAlloc_4005_, 6, v_unfold_3995_);
v___x_4000_ = v_reuseFailAlloc_4005_;
goto v_reusejp_3999_;
}
v_reusejp_3999_:
{
lean_object* v___x_4002_; 
if (v_isShared_3989_ == 0)
{
lean_ctor_set(v___x_3988_, 1, v___x_4000_);
v___x_4002_ = v___x_3988_;
goto v_reusejp_4001_;
}
else
{
lean_object* v_reuseFailAlloc_4004_; 
v_reuseFailAlloc_4004_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4004_, 0, v_mctx_3983_);
lean_ctor_set(v_reuseFailAlloc_4004_, 1, v___x_4000_);
lean_ctor_set(v_reuseFailAlloc_4004_, 2, v_zetaDeltaFVarIds_3984_);
lean_ctor_set(v_reuseFailAlloc_4004_, 3, v_postponed_3985_);
lean_ctor_set(v_reuseFailAlloc_4004_, 4, v_diag_3986_);
v___x_4002_ = v_reuseFailAlloc_4004_;
goto v_reusejp_4001_;
}
v_reusejp_4001_:
{
lean_object* v___x_4003_; 
v___x_4003_ = lean_st_ref_put(v_a_3316_, v___x_4002_);
goto v___jp_3949_;
}
}
}
}
}
}
}
}
v___jp_3908_:
{
lean_object* v___x_3909_; 
v___x_3909_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType(v_e_3314_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
if (lean_obj_tag(v___x_3909_) == 0)
{
lean_object* v_a_3910_; uint8_t v___x_3911_; 
v_a_3910_ = lean_ctor_get(v___x_3909_, 0);
v___x_3911_ = l_Lean_Expr_hasMVar(v_a_3910_);
if (v___x_3911_ == 0)
{
lean_object* v___x_3913_; uint8_t v_isShared_3914_; uint8_t v_isSharedCheck_3947_; 
lean_inc(v_a_3910_);
v_isSharedCheck_3947_ = !lean_is_exclusive(v___x_3909_);
if (v_isSharedCheck_3947_ == 0)
{
lean_object* v_unused_3948_; 
v_unused_3948_ = lean_ctor_get(v___x_3909_, 0);
lean_dec(v_unused_3948_);
v___x_3913_ = v___x_3909_;
v_isShared_3914_ = v_isSharedCheck_3947_;
goto v_resetjp_3912_;
}
else
{
lean_dec(v___x_3909_);
v___x_3913_ = lean_box(0);
v_isShared_3914_ = v_isSharedCheck_3947_;
goto v_resetjp_3912_;
}
v_resetjp_3912_:
{
lean_object* v___x_3915_; lean_object* v_cache_3916_; lean_object* v_mctx_3917_; lean_object* v_zetaDeltaFVarIds_3918_; lean_object* v_postponed_3919_; lean_object* v_diag_3920_; lean_object* v___x_3922_; uint8_t v_isShared_3923_; uint8_t v_isSharedCheck_3946_; 
v___x_3915_ = lean_st_ref_take(v_a_3316_);
v_cache_3916_ = lean_ctor_get(v___x_3915_, 1);
v_mctx_3917_ = lean_ctor_get(v___x_3915_, 0);
v_zetaDeltaFVarIds_3918_ = lean_ctor_get(v___x_3915_, 2);
v_postponed_3919_ = lean_ctor_get(v___x_3915_, 3);
v_diag_3920_ = lean_ctor_get(v___x_3915_, 4);
v_isSharedCheck_3946_ = !lean_is_exclusive(v___x_3915_);
if (v_isSharedCheck_3946_ == 0)
{
v___x_3922_ = v___x_3915_;
v_isShared_3923_ = v_isSharedCheck_3946_;
goto v_resetjp_3921_;
}
else
{
lean_inc(v_diag_3920_);
lean_inc(v_postponed_3919_);
lean_inc(v_zetaDeltaFVarIds_3918_);
lean_inc(v_cache_3916_);
lean_inc(v_mctx_3917_);
lean_dec(v___x_3915_);
v___x_3922_ = lean_box(0);
v_isShared_3923_ = v_isSharedCheck_3946_;
goto v_resetjp_3921_;
}
v_resetjp_3921_:
{
lean_object* v_inferType_3924_; lean_object* v_funInfo_3925_; lean_object* v_synthInstance_3926_; lean_object* v_whnf_3927_; lean_object* v_defEqTrans_3928_; lean_object* v_defEqPerm_3929_; lean_object* v_unfold_3930_; lean_object* v___x_3932_; uint8_t v_isShared_3933_; uint8_t v_isSharedCheck_3945_; 
v_inferType_3924_ = lean_ctor_get(v_cache_3916_, 0);
v_funInfo_3925_ = lean_ctor_get(v_cache_3916_, 1);
v_synthInstance_3926_ = lean_ctor_get(v_cache_3916_, 2);
v_whnf_3927_ = lean_ctor_get(v_cache_3916_, 3);
v_defEqTrans_3928_ = lean_ctor_get(v_cache_3916_, 4);
v_defEqPerm_3929_ = lean_ctor_get(v_cache_3916_, 5);
v_unfold_3930_ = lean_ctor_get(v_cache_3916_, 6);
v_isSharedCheck_3945_ = !lean_is_exclusive(v_cache_3916_);
if (v_isSharedCheck_3945_ == 0)
{
v___x_3932_ = v_cache_3916_;
v_isShared_3933_ = v_isSharedCheck_3945_;
goto v_resetjp_3931_;
}
else
{
lean_inc(v_unfold_3930_);
lean_inc(v_defEqPerm_3929_);
lean_inc(v_defEqTrans_3928_);
lean_inc(v_whnf_3927_);
lean_inc(v_synthInstance_3926_);
lean_inc(v_funInfo_3925_);
lean_inc(v_inferType_3924_);
lean_dec(v_cache_3916_);
v___x_3932_ = lean_box(0);
v_isShared_3933_ = v_isSharedCheck_3945_;
goto v_resetjp_3931_;
}
v_resetjp_3931_:
{
lean_object* v___x_3934_; lean_object* v___x_3936_; 
lean_inc(v_a_3910_);
v___x_3934_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1___redArg(v_inferType_3924_, v_a_3904_, v_a_3910_);
if (v_isShared_3933_ == 0)
{
lean_ctor_set(v___x_3932_, 0, v___x_3934_);
v___x_3936_ = v___x_3932_;
goto v_reusejp_3935_;
}
else
{
lean_object* v_reuseFailAlloc_3944_; 
v_reuseFailAlloc_3944_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_3944_, 0, v___x_3934_);
lean_ctor_set(v_reuseFailAlloc_3944_, 1, v_funInfo_3925_);
lean_ctor_set(v_reuseFailAlloc_3944_, 2, v_synthInstance_3926_);
lean_ctor_set(v_reuseFailAlloc_3944_, 3, v_whnf_3927_);
lean_ctor_set(v_reuseFailAlloc_3944_, 4, v_defEqTrans_3928_);
lean_ctor_set(v_reuseFailAlloc_3944_, 5, v_defEqPerm_3929_);
lean_ctor_set(v_reuseFailAlloc_3944_, 6, v_unfold_3930_);
v___x_3936_ = v_reuseFailAlloc_3944_;
goto v_reusejp_3935_;
}
v_reusejp_3935_:
{
lean_object* v___x_3938_; 
if (v_isShared_3923_ == 0)
{
lean_ctor_set(v___x_3922_, 1, v___x_3936_);
v___x_3938_ = v___x_3922_;
goto v_reusejp_3937_;
}
else
{
lean_object* v_reuseFailAlloc_3943_; 
v_reuseFailAlloc_3943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3943_, 0, v_mctx_3917_);
lean_ctor_set(v_reuseFailAlloc_3943_, 1, v___x_3936_);
lean_ctor_set(v_reuseFailAlloc_3943_, 2, v_zetaDeltaFVarIds_3918_);
lean_ctor_set(v_reuseFailAlloc_3943_, 3, v_postponed_3919_);
lean_ctor_set(v_reuseFailAlloc_3943_, 4, v_diag_3920_);
v___x_3938_ = v_reuseFailAlloc_3943_;
goto v_reusejp_3937_;
}
v_reusejp_3937_:
{
lean_object* v___x_3939_; lean_object* v___x_3941_; 
v___x_3939_ = lean_st_ref_put(v_a_3316_, v___x_3938_);
if (v_isShared_3914_ == 0)
{
v___x_3941_ = v___x_3913_;
goto v_reusejp_3940_;
}
else
{
lean_object* v_reuseFailAlloc_3942_; 
v_reuseFailAlloc_3942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3942_, 0, v_a_3910_);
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
}
}
else
{
lean_dec(v_a_3904_);
return v___x_3909_;
}
}
else
{
lean_dec(v_a_3904_);
return v___x_3909_;
}
}
v___jp_3949_:
{
lean_object* v_toCold_3950_; lean_object* v_cancelTk_x3f_3951_; 
v_toCold_3950_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3951_ = lean_ctor_get(v_toCold_3950_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3951_) == 1)
{
lean_object* v_val_3952_; uint8_t v___x_3953_; 
v_val_3952_ = lean_ctor_get(v_cancelTk_x3f_3951_, 0);
v___x_3953_ = l_IO_CancelToken_isSet(v_val_3952_);
if (v___x_3953_ == 0)
{
goto v___jp_3908_;
}
else
{
lean_object* v___x_3954_; lean_object* v_a_3955_; lean_object* v___x_3957_; uint8_t v_isShared_3958_; uint8_t v_isSharedCheck_3962_; 
lean_dec(v_a_3904_);
lean_dec_ref(v_e_3314_);
v___x_3954_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3955_ = lean_ctor_get(v___x_3954_, 0);
v_isSharedCheck_3962_ = !lean_is_exclusive(v___x_3954_);
if (v_isSharedCheck_3962_ == 0)
{
v___x_3957_ = v___x_3954_;
v_isShared_3958_ = v_isSharedCheck_3962_;
goto v_resetjp_3956_;
}
else
{
lean_inc(v_a_3955_);
lean_dec(v___x_3954_);
v___x_3957_ = lean_box(0);
v_isShared_3958_ = v_isSharedCheck_3962_;
goto v_resetjp_3956_;
}
v_resetjp_3956_:
{
lean_object* v___x_3960_; 
if (v_isShared_3958_ == 0)
{
v___x_3960_ = v___x_3957_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3961_; 
v_reuseFailAlloc_3961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3961_, 0, v_a_3955_);
v___x_3960_ = v_reuseFailAlloc_3961_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
return v___x_3960_;
}
}
}
}
else
{
goto v___jp_3908_;
}
}
}
}
else
{
lean_object* v_a_4010_; lean_object* v___x_4012_; uint8_t v_isShared_4013_; uint8_t v_isSharedCheck_4017_; 
lean_dec_ref(v_e_3314_);
v_a_4010_ = lean_ctor_get(v___x_3903_, 0);
v_isSharedCheck_4017_ = !lean_is_exclusive(v___x_3903_);
if (v_isSharedCheck_4017_ == 0)
{
v___x_4012_ = v___x_3903_;
v_isShared_4013_ = v_isSharedCheck_4017_;
goto v_resetjp_4011_;
}
else
{
lean_inc(v_a_4010_);
lean_dec(v___x_3903_);
v___x_4012_ = lean_box(0);
v_isShared_4013_ = v_isSharedCheck_4017_;
goto v_resetjp_4011_;
}
v_resetjp_4011_:
{
lean_object* v___x_4015_; 
if (v_isShared_4013_ == 0)
{
v___x_4015_ = v___x_4012_;
goto v_reusejp_4014_;
}
else
{
lean_object* v_reuseFailAlloc_4016_; 
v_reuseFailAlloc_4016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4016_, 0, v_a_4010_);
v___x_4015_ = v_reuseFailAlloc_4016_;
goto v_reusejp_4014_;
}
v_reusejp_4014_:
{
return v___x_4015_;
}
}
}
}
else
{
goto v___jp_3336_;
}
}
}
}
v___jp_3320_:
{
lean_object* v_toCold_3321_; lean_object* v_cancelTk_x3f_3322_; 
v_toCold_3321_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3322_ = lean_ctor_get(v_toCold_3321_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3322_) == 1)
{
lean_object* v_val_3323_; uint8_t v___x_3324_; 
v_val_3323_ = lean_ctor_get(v_cancelTk_x3f_3322_, 0);
v___x_3324_ = l_IO_CancelToken_isSet(v_val_3323_);
if (v___x_3324_ == 0)
{
lean_object* v___x_3325_; 
v___x_3325_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType(v_e_3314_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3325_;
}
else
{
lean_object* v___x_3326_; lean_object* v_a_3327_; lean_object* v___x_3329_; uint8_t v_isShared_3330_; uint8_t v_isSharedCheck_3334_; 
lean_dec_ref(v_e_3314_);
v___x_3326_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3327_ = lean_ctor_get(v___x_3326_, 0);
v_isSharedCheck_3334_ = !lean_is_exclusive(v___x_3326_);
if (v_isSharedCheck_3334_ == 0)
{
v___x_3329_ = v___x_3326_;
v_isShared_3330_ = v_isSharedCheck_3334_;
goto v_resetjp_3328_;
}
else
{
lean_inc(v_a_3327_);
lean_dec(v___x_3326_);
v___x_3329_ = lean_box(0);
v_isShared_3330_ = v_isSharedCheck_3334_;
goto v_resetjp_3328_;
}
v_resetjp_3328_:
{
lean_object* v___x_3332_; 
if (v_isShared_3330_ == 0)
{
v___x_3332_ = v___x_3329_;
goto v_reusejp_3331_;
}
else
{
lean_object* v_reuseFailAlloc_3333_; 
v_reuseFailAlloc_3333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3333_, 0, v_a_3327_);
v___x_3332_ = v_reuseFailAlloc_3333_;
goto v_reusejp_3331_;
}
v_reusejp_3331_:
{
return v___x_3332_;
}
}
}
}
else
{
lean_object* v___x_3335_; 
v___x_3335_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferForallType(v_e_3314_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3335_;
}
}
v___jp_3336_:
{
lean_object* v_toCold_3337_; lean_object* v_cancelTk_x3f_3338_; 
v_toCold_3337_ = lean_ctor_get(v_a_3317_, 0);
v_cancelTk_x3f_3338_ = lean_ctor_get(v_toCold_3337_, 10);
if (lean_obj_tag(v_cancelTk_x3f_3338_) == 1)
{
lean_object* v_val_3339_; uint8_t v___x_3340_; 
v_val_3339_ = lean_ctor_get(v_cancelTk_x3f_3338_, 0);
v___x_3340_ = l_IO_CancelToken_isSet(v_val_3339_);
if (v___x_3340_ == 0)
{
lean_object* v___x_3341_; 
v___x_3341_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType(v_e_3314_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3341_;
}
else
{
lean_object* v___x_3342_; lean_object* v_a_3343_; lean_object* v___x_3345_; uint8_t v_isShared_3346_; uint8_t v_isSharedCheck_3350_; 
lean_dec_ref(v_e_3314_);
v___x_3342_ = l_Lean_throwInterruptException___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__0___redArg();
v_a_3343_ = lean_ctor_get(v___x_3342_, 0);
v_isSharedCheck_3350_ = !lean_is_exclusive(v___x_3342_);
if (v_isSharedCheck_3350_ == 0)
{
v___x_3345_ = v___x_3342_;
v_isShared_3346_ = v_isSharedCheck_3350_;
goto v_resetjp_3344_;
}
else
{
lean_inc(v_a_3343_);
lean_dec(v___x_3342_);
v___x_3345_ = lean_box(0);
v_isShared_3346_ = v_isSharedCheck_3350_;
goto v_resetjp_3344_;
}
v_resetjp_3344_:
{
lean_object* v___x_3348_; 
if (v_isShared_3346_ == 0)
{
v___x_3348_ = v___x_3345_;
goto v_reusejp_3347_;
}
else
{
lean_object* v_reuseFailAlloc_3349_; 
v_reuseFailAlloc_3349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3349_, 0, v_a_3343_);
v___x_3348_ = v_reuseFailAlloc_3349_;
goto v_reusejp_3347_;
}
v_reusejp_3347_:
{
return v___x_3348_;
}
}
}
}
else
{
lean_object* v___x_3351_; 
v___x_3351_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferLambdaType(v_e_3314_, v_a_3315_, v_a_3316_, v_a_3317_, v_a_3318_);
return v___x_3351_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer___boxed(lean_object* v_e_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_, lean_object* v_a_4022_, lean_object* v_a_4023_){
_start:
{
lean_object* v_res_4024_; 
v_res_4024_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer(v_e_4018_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_);
lean_dec(v_a_4022_);
lean_dec_ref(v_a_4021_);
lean_dec(v_a_4020_);
lean_dec_ref(v_a_4019_);
return v_res_4024_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1(lean_object* v_00_u03b2_4025_, lean_object* v_x_4026_, lean_object* v_x_4027_, lean_object* v_x_4028_){
_start:
{
lean_object* v___x_4029_; 
v___x_4029_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1___redArg(v_x_4026_, v_x_4027_, v_x_4028_);
return v___x_4029_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2(lean_object* v_00_u03b2_4030_, lean_object* v_x_4031_, lean_object* v_x_4032_){
_start:
{
lean_object* v___x_4033_; 
v___x_4033_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___redArg(v_x_4031_, v_x_4032_);
return v___x_4033_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2___boxed(lean_object* v_00_u03b2_4034_, lean_object* v_x_4035_, lean_object* v_x_4036_){
_start:
{
lean_object* v_res_4037_; 
v_res_4037_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2(v_00_u03b2_4034_, v_x_4035_, v_x_4036_);
lean_dec_ref(v_x_4036_);
lean_dec_ref(v_x_4035_);
return v_res_4037_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3(lean_object* v_00_u03b2_4038_, lean_object* v_x_4039_, lean_object* v_x_4040_){
_start:
{
lean_object* v___x_4041_; 
v___x_4041_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___redArg(v_x_4039_, v_x_4040_);
return v___x_4041_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3___boxed(lean_object* v_00_u03b2_4042_, lean_object* v_x_4043_, lean_object* v_x_4044_){
_start:
{
lean_object* v_res_4045_; 
v_res_4045_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3(v_00_u03b2_4042_, v_x_4043_, v_x_4044_);
lean_dec_ref(v_x_4044_);
return v_res_4045_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1(lean_object* v_00_u03b2_4046_, lean_object* v_x_4047_, size_t v_x_4048_, size_t v_x_4049_, lean_object* v_x_4050_, lean_object* v_x_4051_){
_start:
{
lean_object* v___x_4052_; 
v___x_4052_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___redArg(v_x_4047_, v_x_4048_, v_x_4049_, v_x_4050_, v_x_4051_);
return v___x_4052_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1___boxed(lean_object* v_00_u03b2_4053_, lean_object* v_x_4054_, lean_object* v_x_4055_, lean_object* v_x_4056_, lean_object* v_x_4057_, lean_object* v_x_4058_){
_start:
{
size_t v_x_5606__boxed_4059_; size_t v_x_5607__boxed_4060_; lean_object* v_res_4061_; 
v_x_5606__boxed_4059_ = lean_unbox_usize(v_x_4055_);
lean_dec(v_x_4055_);
v_x_5607__boxed_4060_ = lean_unbox_usize(v_x_4056_);
lean_dec(v_x_4056_);
v_res_4061_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1(v_00_u03b2_4053_, v_x_4054_, v_x_5606__boxed_4059_, v_x_5607__boxed_4060_, v_x_4057_, v_x_4058_);
return v_res_4061_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3(lean_object* v_00_u03b2_4062_, lean_object* v_x_4063_, size_t v_x_4064_, lean_object* v_x_4065_){
_start:
{
lean_object* v___x_4066_; 
v___x_4066_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___redArg(v_x_4063_, v_x_4064_, v_x_4065_);
return v___x_4066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3___boxed(lean_object* v_00_u03b2_4067_, lean_object* v_x_4068_, lean_object* v_x_4069_, lean_object* v_x_4070_){
_start:
{
size_t v_x_5623__boxed_4071_; lean_object* v_res_4072_; 
v_x_5623__boxed_4071_ = lean_unbox_usize(v_x_4069_);
lean_dec(v_x_4069_);
v_res_4072_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3(v_00_u03b2_4067_, v_x_4068_, v_x_5623__boxed_4071_, v_x_4070_);
lean_dec_ref(v_x_4070_);
lean_dec_ref(v_x_4068_);
return v_res_4072_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5(lean_object* v_00_u03b2_4073_, lean_object* v_x_4074_, size_t v_x_4075_, lean_object* v_x_4076_){
_start:
{
lean_object* v___x_4077_; 
v___x_4077_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___redArg(v_x_4074_, v_x_4075_, v_x_4076_);
return v___x_4077_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5___boxed(lean_object* v_00_u03b2_4078_, lean_object* v_x_4079_, lean_object* v_x_4080_, lean_object* v_x_4081_){
_start:
{
size_t v_x_5634__boxed_4082_; lean_object* v_res_4083_; 
v_x_5634__boxed_4082_ = lean_unbox_usize(v_x_4080_);
lean_dec(v_x_4080_);
v_res_4083_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__3_spec__5(v_00_u03b2_4078_, v_x_4079_, v_x_5634__boxed_4082_, v_x_4081_);
lean_dec_ref(v_x_4081_);
return v_res_4083_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_4084_, lean_object* v_n_4085_, lean_object* v_k_4086_, lean_object* v_v_4087_){
_start:
{
lean_object* v___x_4088_; 
v___x_4088_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2___redArg(v_n_4085_, v_k_4086_, v_v_4087_);
return v___x_4088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_4089_, size_t v_depth_4090_, lean_object* v_keys_4091_, lean_object* v_vals_4092_, lean_object* v_heq_4093_, lean_object* v_i_4094_, lean_object* v_entries_4095_){
_start:
{
lean_object* v___x_4096_; 
v___x_4096_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___redArg(v_depth_4090_, v_keys_4091_, v_vals_4092_, v_i_4094_, v_entries_4095_);
return v___x_4096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_4097_, lean_object* v_depth_4098_, lean_object* v_keys_4099_, lean_object* v_vals_4100_, lean_object* v_heq_4101_, lean_object* v_i_4102_, lean_object* v_entries_4103_){
_start:
{
size_t v_depth_boxed_4104_; lean_object* v_res_4105_; 
v_depth_boxed_4104_ = lean_unbox_usize(v_depth_4098_);
lean_dec(v_depth_4098_);
v_res_4105_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__3(v_00_u03b2_4097_, v_depth_boxed_4104_, v_keys_4099_, v_vals_4100_, v_heq_4101_, v_i_4102_, v_entries_4103_);
lean_dec_ref(v_vals_4100_);
lean_dec_ref(v_keys_4099_);
return v_res_4105_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_4106_, lean_object* v_keys_4107_, lean_object* v_vals_4108_, lean_object* v_heq_4109_, lean_object* v_i_4110_, lean_object* v_k_4111_){
_start:
{
lean_object* v___x_4112_; 
v___x_4112_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___redArg(v_keys_4107_, v_vals_4108_, v_i_4110_, v_k_4111_);
return v___x_4112_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_4113_, lean_object* v_keys_4114_, lean_object* v_vals_4115_, lean_object* v_heq_4116_, lean_object* v_i_4117_, lean_object* v_k_4118_){
_start:
{
lean_object* v_res_4119_; 
v_res_4119_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__2_spec__3_spec__6(v_00_u03b2_4113_, v_keys_4114_, v_vals_4115_, v_heq_4116_, v_i_4117_, v_k_4118_);
lean_dec_ref(v_k_4118_);
lean_dec_ref(v_vals_4115_);
lean_dec_ref(v_keys_4114_);
return v_res_4119_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_4120_, lean_object* v_x_4121_, lean_object* v_x_4122_, lean_object* v_x_4123_, lean_object* v_x_4124_){
_start:
{
lean_object* v___x_4125_; 
v___x_4125_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer_spec__1_spec__1_spec__2_spec__5___redArg(v_x_4121_, v_x_4122_, v_x_4123_, v_x_4124_);
return v___x_4125_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_4131_; lean_object* v___x_4132_; 
v___x_4131_ = l_Lean_maxRecDepthErrorMessage;
v___x_4132_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4132_, 0, v___x_4131_);
return v___x_4132_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_4133_; lean_object* v___x_4134_; 
v___x_4133_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__3);
v___x_4134_ = l_Lean_MessageData_ofFormat(v___x_4133_);
return v___x_4134_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; 
v___x_4135_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__4);
v___x_4136_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__2));
v___x_4137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4137_, 0, v___x_4136_);
lean_ctor_set(v___x_4137_, 1, v___x_4135_);
return v___x_4137_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg(lean_object* v_ref_4138_){
_start:
{
lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; 
v___x_4140_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___closed__5);
v___x_4141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4141_, 0, v_ref_4138_);
lean_ctor_set(v___x_4141_, 1, v___x_4140_);
v___x_4142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4142_, 0, v___x_4141_);
return v___x_4142_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg___boxed(lean_object* v_ref_4143_, lean_object* v___y_4144_){
_start:
{
lean_object* v_res_4145_; 
v_res_4145_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg(v_ref_4143_);
return v_res_4145_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0(lean_object* v_00_u03b1_4146_, lean_object* v_ref_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_){
_start:
{
lean_object* v___x_4153_; 
v___x_4153_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg(v_ref_4147_);
return v___x_4153_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___boxed(lean_object* v_00_u03b1_4154_, lean_object* v_ref_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_){
_start:
{
lean_object* v_res_4161_; 
v_res_4161_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0(v_00_u03b1_4154_, v_ref_4155_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_);
lean_dec(v___y_4159_);
lean_dec_ref(v___y_4158_);
lean_dec(v___y_4157_);
lean_dec_ref(v___y_4156_);
return v_res_4161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferTypeImp___lam__0(lean_object* v_e_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_){
_start:
{
lean_object* v___x_4215_; uint8_t v_beta_4216_; 
v___x_4215_ = l_Lean_Meta_Context_config(v___y_4163_);
v_beta_4216_ = lean_ctor_get_uint8(v___x_4215_, 13);
if (v_beta_4216_ == 0)
{
lean_dec_ref(v___x_4215_);
goto v___jp_4168_;
}
else
{
uint8_t v_iota_4217_; 
v_iota_4217_ = lean_ctor_get_uint8(v___x_4215_, 12);
if (v_iota_4217_ == 0)
{
lean_dec_ref(v___x_4215_);
goto v___jp_4168_;
}
else
{
uint8_t v_zeta_4218_; 
v_zeta_4218_ = lean_ctor_get_uint8(v___x_4215_, 15);
if (v_zeta_4218_ == 0)
{
lean_dec_ref(v___x_4215_);
goto v___jp_4168_;
}
else
{
uint8_t v_zetaHave_4219_; 
v_zetaHave_4219_ = lean_ctor_get_uint8(v___x_4215_, 18);
if (v_zetaHave_4219_ == 0)
{
lean_dec_ref(v___x_4215_);
goto v___jp_4168_;
}
else
{
uint8_t v_zetaDelta_4220_; 
v_zetaDelta_4220_ = lean_ctor_get_uint8(v___x_4215_, 16);
if (v_zetaDelta_4220_ == 0)
{
lean_dec_ref(v___x_4215_);
goto v___jp_4168_;
}
else
{
uint8_t v_etaStruct_4221_; uint8_t v_proj_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; uint8_t v___x_4226_; 
v_etaStruct_4221_ = lean_ctor_get_uint8(v___x_4215_, 10);
v_proj_4222_ = lean_ctor_get_uint8(v___x_4215_, 14);
lean_dec_ref(v___x_4215_);
v___x_4223_ = lean_box(v_proj_4222_);
v___x_4224_ = lean_obj_tag_nat(v___x_4223_);
lean_dec(v___x_4223_);
v___x_4225_ = lean_unsigned_to_nat(2u);
v___x_4226_ = lean_nat_dec_eq(v___x_4224_, v___x_4225_);
if (v___x_4226_ == 0)
{
goto v___jp_4168_;
}
else
{
uint8_t v___x_4227_; uint8_t v___x_4228_; 
v___x_4227_ = 0;
v___x_4228_ = l_Lean_Meta_instBEqEtaStructMode_beq(v_etaStruct_4221_, v___x_4227_);
if (v___x_4228_ == 0)
{
goto v___jp_4168_;
}
else
{
lean_object* v___x_4229_; 
v___x_4229_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer(v_e_4162_, v___y_4163_, v___y_4164_, v___y_4165_, v___y_4166_);
lean_dec_ref(v___y_4163_);
return v___x_4229_;
}
}
}
}
}
}
}
v___jp_4168_:
{
lean_object* v___x_4169_; uint8_t v_foApprox_4170_; uint8_t v_ctxApprox_4171_; uint8_t v_quasiPatternApprox_4172_; uint8_t v_constApprox_4173_; uint8_t v_isDefEqStuckEx_4174_; uint8_t v_unificationHints_4175_; uint8_t v_proofIrrelevance_4176_; uint8_t v_assignSyntheticOpaque_4177_; uint8_t v_offsetCnstrs_4178_; uint8_t v_transparency_4179_; uint8_t v_univApprox_4180_; uint8_t v_zetaUnused_4181_; uint8_t v_canUnfoldPredicateConfig_4182_; uint8_t v_stringLitToCtor_4183_; lean_object* v___x_4185_; uint8_t v_isShared_4186_; uint8_t v_isSharedCheck_4214_; 
v___x_4169_ = l_Lean_Meta_Context_config(v___y_4163_);
v_foApprox_4170_ = lean_ctor_get_uint8(v___x_4169_, 0);
v_ctxApprox_4171_ = lean_ctor_get_uint8(v___x_4169_, 1);
v_quasiPatternApprox_4172_ = lean_ctor_get_uint8(v___x_4169_, 2);
v_constApprox_4173_ = lean_ctor_get_uint8(v___x_4169_, 3);
v_isDefEqStuckEx_4174_ = lean_ctor_get_uint8(v___x_4169_, 4);
v_unificationHints_4175_ = lean_ctor_get_uint8(v___x_4169_, 5);
v_proofIrrelevance_4176_ = lean_ctor_get_uint8(v___x_4169_, 6);
v_assignSyntheticOpaque_4177_ = lean_ctor_get_uint8(v___x_4169_, 7);
v_offsetCnstrs_4178_ = lean_ctor_get_uint8(v___x_4169_, 8);
v_transparency_4179_ = lean_ctor_get_uint8(v___x_4169_, 9);
v_univApprox_4180_ = lean_ctor_get_uint8(v___x_4169_, 11);
v_zetaUnused_4181_ = lean_ctor_get_uint8(v___x_4169_, 17);
v_canUnfoldPredicateConfig_4182_ = lean_ctor_get_uint8(v___x_4169_, 19);
v_stringLitToCtor_4183_ = lean_ctor_get_uint8(v___x_4169_, 20);
v_isSharedCheck_4214_ = !lean_is_exclusive(v___x_4169_);
if (v_isSharedCheck_4214_ == 0)
{
v___x_4185_ = v___x_4169_;
v_isShared_4186_ = v_isSharedCheck_4214_;
goto v_resetjp_4184_;
}
else
{
lean_dec(v___x_4169_);
v___x_4185_ = lean_box(0);
v_isShared_4186_ = v_isSharedCheck_4214_;
goto v_resetjp_4184_;
}
v_resetjp_4184_:
{
uint8_t v___x_4187_; uint8_t v___x_4188_; uint8_t v___x_4189_; lean_object* v___x_4191_; 
v___x_4187_ = 1;
v___x_4188_ = 0;
v___x_4189_ = 2;
if (v_isShared_4186_ == 0)
{
v___x_4191_ = v___x_4185_;
goto v_reusejp_4190_;
}
else
{
lean_object* v_reuseFailAlloc_4213_; 
v_reuseFailAlloc_4213_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 0, v_foApprox_4170_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 1, v_ctxApprox_4171_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 2, v_quasiPatternApprox_4172_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 3, v_constApprox_4173_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 4, v_isDefEqStuckEx_4174_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 5, v_unificationHints_4175_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 6, v_proofIrrelevance_4176_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 7, v_assignSyntheticOpaque_4177_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 8, v_offsetCnstrs_4178_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 9, v_transparency_4179_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 11, v_univApprox_4180_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 17, v_zetaUnused_4181_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 19, v_canUnfoldPredicateConfig_4182_);
lean_ctor_set_uint8(v_reuseFailAlloc_4213_, 20, v_stringLitToCtor_4183_);
v___x_4191_ = v_reuseFailAlloc_4213_;
goto v_reusejp_4190_;
}
v_reusejp_4190_:
{
uint8_t v_trackZetaDelta_4192_; lean_object* v_zetaDeltaSet_4193_; lean_object* v_lctx_4194_; lean_object* v_localInstances_4195_; lean_object* v_defEqCtx_x3f_4196_; lean_object* v_synthPendingDepth_4197_; lean_object* v_customCanUnfoldPredicate_x3f_4198_; uint8_t v_univApprox_4199_; uint8_t v_inTypeClassResolution_4200_; uint8_t v_cacheInferType_4201_; lean_object* v___x_4203_; uint8_t v_isShared_4204_; uint8_t v_isSharedCheck_4211_; 
lean_ctor_set_uint8(v___x_4191_, 10, v___x_4188_);
lean_ctor_set_uint8(v___x_4191_, 12, v___x_4187_);
lean_ctor_set_uint8(v___x_4191_, 13, v___x_4187_);
lean_ctor_set_uint8(v___x_4191_, 14, v___x_4189_);
lean_ctor_set_uint8(v___x_4191_, 15, v___x_4187_);
lean_ctor_set_uint8(v___x_4191_, 16, v___x_4187_);
lean_ctor_set_uint8(v___x_4191_, 18, v___x_4187_);
v_trackZetaDelta_4192_ = lean_ctor_get_uint8(v___y_4163_, sizeof(void*)*7);
v_zetaDeltaSet_4193_ = lean_ctor_get(v___y_4163_, 1);
v_lctx_4194_ = lean_ctor_get(v___y_4163_, 2);
v_localInstances_4195_ = lean_ctor_get(v___y_4163_, 3);
v_defEqCtx_x3f_4196_ = lean_ctor_get(v___y_4163_, 4);
v_synthPendingDepth_4197_ = lean_ctor_get(v___y_4163_, 5);
v_customCanUnfoldPredicate_x3f_4198_ = lean_ctor_get(v___y_4163_, 6);
v_univApprox_4199_ = lean_ctor_get_uint8(v___y_4163_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4200_ = lean_ctor_get_uint8(v___y_4163_, sizeof(void*)*7 + 2);
v_cacheInferType_4201_ = lean_ctor_get_uint8(v___y_4163_, sizeof(void*)*7 + 3);
v_isSharedCheck_4211_ = !lean_is_exclusive(v___y_4163_);
if (v_isSharedCheck_4211_ == 0)
{
lean_object* v_unused_4212_; 
v_unused_4212_ = lean_ctor_get(v___y_4163_, 0);
lean_dec(v_unused_4212_);
v___x_4203_ = v___y_4163_;
v_isShared_4204_ = v_isSharedCheck_4211_;
goto v_resetjp_4202_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_4198_);
lean_inc(v_synthPendingDepth_4197_);
lean_inc(v_defEqCtx_x3f_4196_);
lean_inc(v_localInstances_4195_);
lean_inc(v_lctx_4194_);
lean_inc(v_zetaDeltaSet_4193_);
lean_dec(v___y_4163_);
v___x_4203_ = lean_box(0);
v_isShared_4204_ = v_isSharedCheck_4211_;
goto v_resetjp_4202_;
}
v_resetjp_4202_:
{
uint64_t v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4208_; 
v___x_4205_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4191_);
v___x_4206_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4206_, 0, v___x_4191_);
lean_ctor_set_uint64(v___x_4206_, sizeof(void*)*1, v___x_4205_);
if (v_isShared_4204_ == 0)
{
lean_ctor_set(v___x_4203_, 0, v___x_4206_);
v___x_4208_ = v___x_4203_;
goto v_reusejp_4207_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v___x_4206_);
lean_ctor_set(v_reuseFailAlloc_4210_, 1, v_zetaDeltaSet_4193_);
lean_ctor_set(v_reuseFailAlloc_4210_, 2, v_lctx_4194_);
lean_ctor_set(v_reuseFailAlloc_4210_, 3, v_localInstances_4195_);
lean_ctor_set(v_reuseFailAlloc_4210_, 4, v_defEqCtx_x3f_4196_);
lean_ctor_set(v_reuseFailAlloc_4210_, 5, v_synthPendingDepth_4197_);
lean_ctor_set(v_reuseFailAlloc_4210_, 6, v_customCanUnfoldPredicate_x3f_4198_);
lean_ctor_set_uint8(v_reuseFailAlloc_4210_, sizeof(void*)*7, v_trackZetaDelta_4192_);
lean_ctor_set_uint8(v_reuseFailAlloc_4210_, sizeof(void*)*7 + 1, v_univApprox_4199_);
lean_ctor_set_uint8(v_reuseFailAlloc_4210_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4200_);
lean_ctor_set_uint8(v_reuseFailAlloc_4210_, sizeof(void*)*7 + 3, v_cacheInferType_4201_);
v___x_4208_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4207_;
}
v_reusejp_4207_:
{
lean_object* v___x_4209_; 
v___x_4209_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferTypeImp_infer(v_e_4162_, v___x_4208_, v___y_4164_, v___y_4165_, v___y_4166_);
lean_dec_ref(v___x_4208_);
return v___x_4209_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferTypeImp___lam__0___boxed(lean_object* v_e_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_){
_start:
{
lean_object* v_res_4236_; 
v_res_4236_ = l_Lean_Meta_inferTypeImp___lam__0(v_e_4230_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_);
lean_dec(v___y_4234_);
lean_dec_ref(v___y_4233_);
lean_dec(v___y_4232_);
return v_res_4236_;
}
}
LEAN_EXPORT lean_object* lean_infer_type(lean_object* v_e_4237_, lean_object* v_a_4238_, lean_object* v_a_4239_, lean_object* v_a_4240_, lean_object* v_a_4241_){
_start:
{
lean_object* v___y_4244_; lean_object* v_toCold_4261_; lean_object* v_currRecDepth_4262_; lean_object* v_ref_4263_; uint16_t v_optionFlags_4264_; uint8_t v_suppressElabErrors_4265_; uint8_t v_checkDeprecated_4266_; uint8_t v_isRecordingDeps_4267_; lean_object* v_maxRecDepth_4268_; lean_object* v___x_4292_; uint8_t v___x_4293_; 
v_toCold_4261_ = lean_ctor_get(v_a_4240_, 0);
v_currRecDepth_4262_ = lean_ctor_get(v_a_4240_, 1);
v_ref_4263_ = lean_ctor_get(v_a_4240_, 2);
v_optionFlags_4264_ = lean_ctor_get_uint16(v_a_4240_, sizeof(void*)*3);
v_suppressElabErrors_4265_ = lean_ctor_get_uint8(v_a_4240_, sizeof(void*)*3 + 2);
v_checkDeprecated_4266_ = lean_ctor_get_uint8(v_a_4240_, sizeof(void*)*3 + 3);
v_isRecordingDeps_4267_ = lean_ctor_get_uint8(v_a_4240_, sizeof(void*)*3 + 4);
v_maxRecDepth_4268_ = lean_ctor_get(v_toCold_4261_, 3);
v___x_4292_ = lean_unsigned_to_nat(0u);
v___x_4293_ = lean_nat_dec_eq(v_maxRecDepth_4268_, v___x_4292_);
if (v___x_4293_ == 0)
{
uint8_t v___x_4294_; 
v___x_4294_ = lean_nat_dec_eq(v_currRecDepth_4262_, v_maxRecDepth_4268_);
if (v___x_4294_ == 0)
{
goto v___jp_4269_;
}
else
{
lean_object* v___x_4295_; 
lean_dec_ref(v_e_4237_);
lean_inc(v_ref_4263_);
v___x_4295_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_inferTypeImp_spec__0___redArg(v_ref_4263_);
return v___x_4295_;
}
}
else
{
goto v___jp_4269_;
}
v___jp_4243_:
{
if (lean_obj_tag(v___y_4244_) == 0)
{
lean_object* v_a_4245_; lean_object* v___x_4247_; uint8_t v_isShared_4248_; uint8_t v_isSharedCheck_4252_; 
v_a_4245_ = lean_ctor_get(v___y_4244_, 0);
v_isSharedCheck_4252_ = !lean_is_exclusive(v___y_4244_);
if (v_isSharedCheck_4252_ == 0)
{
v___x_4247_ = v___y_4244_;
v_isShared_4248_ = v_isSharedCheck_4252_;
goto v_resetjp_4246_;
}
else
{
lean_inc(v_a_4245_);
lean_dec(v___y_4244_);
v___x_4247_ = lean_box(0);
v_isShared_4248_ = v_isSharedCheck_4252_;
goto v_resetjp_4246_;
}
v_resetjp_4246_:
{
lean_object* v___x_4250_; 
if (v_isShared_4248_ == 0)
{
v___x_4250_ = v___x_4247_;
goto v_reusejp_4249_;
}
else
{
lean_object* v_reuseFailAlloc_4251_; 
v_reuseFailAlloc_4251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4251_, 0, v_a_4245_);
v___x_4250_ = v_reuseFailAlloc_4251_;
goto v_reusejp_4249_;
}
v_reusejp_4249_:
{
return v___x_4250_;
}
}
}
else
{
lean_object* v_a_4253_; lean_object* v___x_4255_; uint8_t v_isShared_4256_; uint8_t v_isSharedCheck_4260_; 
v_a_4253_ = lean_ctor_get(v___y_4244_, 0);
v_isSharedCheck_4260_ = !lean_is_exclusive(v___y_4244_);
if (v_isSharedCheck_4260_ == 0)
{
v___x_4255_ = v___y_4244_;
v_isShared_4256_ = v_isSharedCheck_4260_;
goto v_resetjp_4254_;
}
else
{
lean_inc(v_a_4253_);
lean_dec(v___y_4244_);
v___x_4255_ = lean_box(0);
v_isShared_4256_ = v_isSharedCheck_4260_;
goto v_resetjp_4254_;
}
v_resetjp_4254_:
{
lean_object* v___x_4258_; 
if (v_isShared_4256_ == 0)
{
v___x_4258_ = v___x_4255_;
goto v_reusejp_4257_;
}
else
{
lean_object* v_reuseFailAlloc_4259_; 
v_reuseFailAlloc_4259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4259_, 0, v_a_4253_);
v___x_4258_ = v_reuseFailAlloc_4259_;
goto v_reusejp_4257_;
}
v_reusejp_4257_:
{
return v___x_4258_;
}
}
}
}
v___jp_4269_:
{
lean_object* v___x_4270_; uint8_t v_transparency_4271_; lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; uint8_t v___x_4275_; uint8_t v___x_4276_; 
v___x_4270_ = l_Lean_Meta_Context_config(v_a_4238_);
v_transparency_4271_ = lean_ctor_get_uint8(v___x_4270_, 9);
lean_dec_ref(v___x_4270_);
v___x_4272_ = lean_unsigned_to_nat(1u);
v___x_4273_ = lean_nat_add(v_currRecDepth_4262_, v___x_4272_);
lean_inc(v_ref_4263_);
lean_inc_ref(v_toCold_4261_);
v___x_4274_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_4274_, 0, v_toCold_4261_);
lean_ctor_set(v___x_4274_, 1, v___x_4273_);
lean_ctor_set(v___x_4274_, 2, v_ref_4263_);
lean_ctor_set_uint16(v___x_4274_, sizeof(void*)*3, v_optionFlags_4264_);
lean_ctor_set_uint8(v___x_4274_, sizeof(void*)*3 + 2, v_suppressElabErrors_4265_);
lean_ctor_set_uint8(v___x_4274_, sizeof(void*)*3 + 3, v_checkDeprecated_4266_);
lean_ctor_set_uint8(v___x_4274_, sizeof(void*)*3 + 4, v_isRecordingDeps_4267_);
v___x_4275_ = 1;
v___x_4276_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_4271_, v___x_4275_);
if (v___x_4276_ == 0)
{
lean_object* v___x_4277_; 
lean_inc_ref(v_a_4238_);
v___x_4277_ = l_Lean_Meta_inferTypeImp___lam__0(v_e_4237_, v_a_4238_, v_a_4239_, v___x_4274_, v_a_4241_);
lean_dec_ref_known(v___x_4274_, 3);
v___y_4244_ = v___x_4277_;
goto v___jp_4243_;
}
else
{
lean_object* v_keyedConfig_4278_; uint8_t v_trackZetaDelta_4279_; lean_object* v_zetaDeltaSet_4280_; lean_object* v_lctx_4281_; lean_object* v_localInstances_4282_; lean_object* v_defEqCtx_x3f_4283_; lean_object* v_synthPendingDepth_4284_; lean_object* v_customCanUnfoldPredicate_x3f_4285_; uint8_t v_univApprox_4286_; uint8_t v_inTypeClassResolution_4287_; uint8_t v_cacheInferType_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; 
v_keyedConfig_4278_ = lean_ctor_get(v_a_4238_, 0);
v_trackZetaDelta_4279_ = lean_ctor_get_uint8(v_a_4238_, sizeof(void*)*7);
v_zetaDeltaSet_4280_ = lean_ctor_get(v_a_4238_, 1);
v_lctx_4281_ = lean_ctor_get(v_a_4238_, 2);
v_localInstances_4282_ = lean_ctor_get(v_a_4238_, 3);
v_defEqCtx_x3f_4283_ = lean_ctor_get(v_a_4238_, 4);
v_synthPendingDepth_4284_ = lean_ctor_get(v_a_4238_, 5);
v_customCanUnfoldPredicate_x3f_4285_ = lean_ctor_get(v_a_4238_, 6);
v_univApprox_4286_ = lean_ctor_get_uint8(v_a_4238_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4287_ = lean_ctor_get_uint8(v_a_4238_, sizeof(void*)*7 + 2);
v_cacheInferType_4288_ = lean_ctor_get_uint8(v_a_4238_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4278_);
v___x_4289_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4275_, v_keyedConfig_4278_);
lean_inc(v_customCanUnfoldPredicate_x3f_4285_);
lean_inc(v_synthPendingDepth_4284_);
lean_inc(v_defEqCtx_x3f_4283_);
lean_inc_ref(v_localInstances_4282_);
lean_inc_ref(v_lctx_4281_);
lean_inc(v_zetaDeltaSet_4280_);
v___x_4290_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4290_, 0, v___x_4289_);
lean_ctor_set(v___x_4290_, 1, v_zetaDeltaSet_4280_);
lean_ctor_set(v___x_4290_, 2, v_lctx_4281_);
lean_ctor_set(v___x_4290_, 3, v_localInstances_4282_);
lean_ctor_set(v___x_4290_, 4, v_defEqCtx_x3f_4283_);
lean_ctor_set(v___x_4290_, 5, v_synthPendingDepth_4284_);
lean_ctor_set(v___x_4290_, 6, v_customCanUnfoldPredicate_x3f_4285_);
lean_ctor_set_uint8(v___x_4290_, sizeof(void*)*7, v_trackZetaDelta_4279_);
lean_ctor_set_uint8(v___x_4290_, sizeof(void*)*7 + 1, v_univApprox_4286_);
lean_ctor_set_uint8(v___x_4290_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4287_);
lean_ctor_set_uint8(v___x_4290_, sizeof(void*)*7 + 3, v_cacheInferType_4288_);
v___x_4291_ = l_Lean_Meta_inferTypeImp___lam__0(v_e_4237_, v___x_4290_, v_a_4239_, v___x_4274_, v_a_4241_);
lean_dec_ref_known(v___x_4274_, 3);
v___y_4244_ = v___x_4291_;
goto v___jp_4243_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferTypeImp___boxed(lean_object* v_e_4296_, lean_object* v_a_4297_, lean_object* v_a_4298_, lean_object* v_a_4299_, lean_object* v_a_4300_, lean_object* v_a_4301_){
_start:
{
lean_object* v_res_4302_; 
v_res_4302_ = lean_infer_type(v_e_4296_, v_a_4297_, v_a_4298_, v_a_4299_, v_a_4300_);
lean_dec(v_a_4300_);
lean_dec_ref(v_a_4299_);
lean_dec(v_a_4298_);
lean_dec_ref(v_a_4297_);
return v_res_4302_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_InferType_0__Lean_Meta_isAlwaysZero(lean_object* v_x_4303_){
_start:
{
switch(lean_obj_tag(v_x_4303_))
{
case 0:
{
uint8_t v___x_4304_; 
v___x_4304_ = 1;
return v___x_4304_;
}
case 2:
{
lean_object* v_a_4305_; lean_object* v_a_4306_; uint8_t v___x_4307_; 
v_a_4305_ = lean_ctor_get(v_x_4303_, 0);
v_a_4306_ = lean_ctor_get(v_x_4303_, 1);
v___x_4307_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isAlwaysZero(v_a_4305_);
if (v___x_4307_ == 0)
{
return v___x_4307_;
}
else
{
v_x_4303_ = v_a_4306_;
goto _start;
}
}
case 3:
{
lean_object* v_a_4309_; 
v_a_4309_ = lean_ctor_get(v_x_4303_, 1);
v_x_4303_ = v_a_4309_;
goto _start;
}
default: 
{
uint8_t v___x_4311_; 
v___x_4311_ = 0;
return v___x_4311_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isAlwaysZero___boxed(lean_object* v_x_4312_){
_start:
{
uint8_t v_res_4313_; lean_object* v_r_4314_; 
v_res_4313_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isAlwaysZero(v_x_4312_);
lean_dec(v_x_4312_);
v_r_4314_ = lean_box(v_res_4313_);
return v_r_4314_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___redArg(lean_object* v_l_4315_, lean_object* v___y_4316_){
_start:
{
lean_object* v___x_4318_; lean_object* v_mctx_4319_; lean_object* v___x_4320_; lean_object* v_fst_4321_; lean_object* v_snd_4322_; lean_object* v___x_4323_; lean_object* v_cache_4324_; lean_object* v_zetaDeltaFVarIds_4325_; lean_object* v_postponed_4326_; lean_object* v_diag_4327_; lean_object* v___x_4329_; uint8_t v_isShared_4330_; uint8_t v_isSharedCheck_4336_; 
v___x_4318_ = lean_st_ref_get(v___y_4316_);
v_mctx_4319_ = lean_ctor_get(v___x_4318_, 0);
lean_inc_ref(v_mctx_4319_);
lean_dec(v___x_4318_);
v___x_4320_ = lean_instantiate_level_mvars(v_mctx_4319_, v_l_4315_);
v_fst_4321_ = lean_ctor_get(v___x_4320_, 0);
lean_inc(v_fst_4321_);
v_snd_4322_ = lean_ctor_get(v___x_4320_, 1);
lean_inc(v_snd_4322_);
lean_dec_ref(v___x_4320_);
v___x_4323_ = lean_st_ref_take(v___y_4316_);
v_cache_4324_ = lean_ctor_get(v___x_4323_, 1);
v_zetaDeltaFVarIds_4325_ = lean_ctor_get(v___x_4323_, 2);
v_postponed_4326_ = lean_ctor_get(v___x_4323_, 3);
v_diag_4327_ = lean_ctor_get(v___x_4323_, 4);
v_isSharedCheck_4336_ = !lean_is_exclusive(v___x_4323_);
if (v_isSharedCheck_4336_ == 0)
{
lean_object* v_unused_4337_; 
v_unused_4337_ = lean_ctor_get(v___x_4323_, 0);
lean_dec(v_unused_4337_);
v___x_4329_ = v___x_4323_;
v_isShared_4330_ = v_isSharedCheck_4336_;
goto v_resetjp_4328_;
}
else
{
lean_inc(v_diag_4327_);
lean_inc(v_postponed_4326_);
lean_inc(v_zetaDeltaFVarIds_4325_);
lean_inc(v_cache_4324_);
lean_dec(v___x_4323_);
v___x_4329_ = lean_box(0);
v_isShared_4330_ = v_isSharedCheck_4336_;
goto v_resetjp_4328_;
}
v_resetjp_4328_:
{
lean_object* v___x_4332_; 
if (v_isShared_4330_ == 0)
{
lean_ctor_set(v___x_4329_, 0, v_fst_4321_);
v___x_4332_ = v___x_4329_;
goto v_reusejp_4331_;
}
else
{
lean_object* v_reuseFailAlloc_4335_; 
v_reuseFailAlloc_4335_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4335_, 0, v_fst_4321_);
lean_ctor_set(v_reuseFailAlloc_4335_, 1, v_cache_4324_);
lean_ctor_set(v_reuseFailAlloc_4335_, 2, v_zetaDeltaFVarIds_4325_);
lean_ctor_set(v_reuseFailAlloc_4335_, 3, v_postponed_4326_);
lean_ctor_set(v_reuseFailAlloc_4335_, 4, v_diag_4327_);
v___x_4332_ = v_reuseFailAlloc_4335_;
goto v_reusejp_4331_;
}
v_reusejp_4331_:
{
lean_object* v___x_4333_; lean_object* v___x_4334_; 
v___x_4333_ = lean_st_ref_put(v___y_4316_, v___x_4332_);
v___x_4334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4334_, 0, v_snd_4322_);
return v___x_4334_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___redArg___boxed(lean_object* v_l_4338_, lean_object* v___y_4339_, lean_object* v___y_4340_){
_start:
{
lean_object* v_res_4341_; 
v_res_4341_ = l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___redArg(v_l_4338_, v___y_4339_);
lean_dec(v___y_4339_);
return v_res_4341_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0(lean_object* v_l_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_, lean_object* v___y_4345_, lean_object* v___y_4346_){
_start:
{
lean_object* v___x_4348_; 
v___x_4348_ = l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___redArg(v_l_4342_, v___y_4344_);
return v___x_4348_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___boxed(lean_object* v_l_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_){
_start:
{
lean_object* v_res_4355_; 
v_res_4355_ = l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0(v_l_4349_, v___y_4350_, v___y_4351_, v___y_4352_, v___y_4353_);
lean_dec(v___y_4353_);
lean_dec_ref(v___y_4352_);
lean_dec(v___y_4351_);
lean_dec_ref(v___y_4350_);
return v_res_4355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(lean_object* v_00_u03c3_4356_, lean_object* v_x_4357_, lean_object* v_x_4358_, lean_object* v_a_4359_, lean_object* v_a_4360_, lean_object* v_a_4361_, lean_object* v_a_4362_){
_start:
{
lean_object* v___y_4369_; 
switch(lean_obj_tag(v_x_4357_))
{
case 3:
{
lean_object* v_u_4390_; lean_object* v___x_4391_; uint8_t v___x_4392_; 
v_u_4390_ = lean_ctor_get(v_x_4357_, 0);
lean_inc(v_u_4390_);
lean_dec_ref_known(v_x_4357_, 1);
v___x_4391_ = lean_unsigned_to_nat(0u);
v___x_4392_ = lean_nat_dec_eq(v_x_4358_, v___x_4391_);
lean_dec(v_x_4358_);
if (v___x_4392_ == 0)
{
lean_dec(v_u_4390_);
lean_dec_ref(v_00_u03c3_4356_);
goto v___jp_4364_;
}
else
{
lean_object* v_paramNames_4393_; lean_object* v_lvls_4394_; uint8_t v___x_4395_; 
v_paramNames_4393_ = lean_ctor_get(v_00_u03c3_4356_, 0);
lean_inc(v_paramNames_4393_);
v_lvls_4394_ = lean_ctor_get(v_00_u03c3_4356_, 1);
lean_inc(v_lvls_4394_);
lean_dec_ref(v_00_u03c3_4356_);
v___x_4395_ = l_List_isEmpty___redArg(v_paramNames_4393_);
if (v___x_4395_ == 0)
{
lean_object* v___x_4396_; 
v___x_4396_ = l_Lean_Level_instantiateParams(v_u_4390_, v_paramNames_4393_, v_lvls_4394_);
v___y_4369_ = v___x_4396_;
goto v___jp_4368_;
}
else
{
lean_dec(v_lvls_4394_);
lean_dec(v_paramNames_4393_);
v___y_4369_ = v_u_4390_;
goto v___jp_4368_;
}
}
}
case 7:
{
lean_object* v_body_4397_; lean_object* v_zero_4398_; uint8_t v_isZero_4399_; 
v_body_4397_ = lean_ctor_get(v_x_4357_, 2);
lean_inc_ref(v_body_4397_);
lean_dec_ref_known(v_x_4357_, 3);
v_zero_4398_ = lean_unsigned_to_nat(0u);
v_isZero_4399_ = lean_nat_dec_eq(v_x_4358_, v_zero_4398_);
if (v_isZero_4399_ == 1)
{
uint8_t v___x_4400_; lean_object* v___x_4401_; lean_object* v___x_4402_; 
lean_dec_ref(v_body_4397_);
lean_dec(v_x_4358_);
lean_dec_ref(v_00_u03c3_4356_);
v___x_4400_ = 0;
v___x_4401_ = lean_box(v___x_4400_);
v___x_4402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4402_, 0, v___x_4401_);
return v___x_4402_;
}
else
{
lean_object* v_one_4403_; lean_object* v_n_4404_; 
v_one_4403_ = lean_unsigned_to_nat(1u);
v_n_4404_ = lean_nat_sub(v_x_4358_, v_one_4403_);
lean_dec(v_x_4358_);
v_x_4357_ = v_body_4397_;
v_x_4358_ = v_n_4404_;
goto _start;
}
}
case 8:
{
lean_object* v_body_4406_; 
v_body_4406_ = lean_ctor_get(v_x_4357_, 3);
lean_inc_ref(v_body_4406_);
lean_dec_ref_known(v_x_4357_, 4);
v_x_4357_ = v_body_4406_;
goto _start;
}
case 10:
{
lean_object* v_expr_4408_; 
v_expr_4408_ = lean_ctor_get(v_x_4357_, 1);
lean_inc_ref(v_expr_4408_);
lean_dec_ref_known(v_x_4357_, 2);
v_x_4357_ = v_expr_4408_;
goto _start;
}
default: 
{
lean_dec(v_x_4358_);
lean_dec_ref(v_x_4357_);
lean_dec_ref(v_00_u03c3_4356_);
goto v___jp_4364_;
}
}
v___jp_4364_:
{
uint8_t v___x_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; 
v___x_4365_ = 2;
v___x_4366_ = lean_box(v___x_4365_);
v___x_4367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4367_, 0, v___x_4366_);
return v___x_4367_;
}
v___jp_4368_:
{
lean_object* v___x_4370_; 
v___x_4370_ = l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___redArg(v___y_4369_, v_a_4360_);
if (lean_obj_tag(v___x_4370_) == 0)
{
lean_object* v_a_4371_; lean_object* v___x_4373_; uint8_t v_isShared_4374_; uint8_t v_isSharedCheck_4381_; 
v_a_4371_ = lean_ctor_get(v___x_4370_, 0);
v_isSharedCheck_4381_ = !lean_is_exclusive(v___x_4370_);
if (v_isSharedCheck_4381_ == 0)
{
v___x_4373_ = v___x_4370_;
v_isShared_4374_ = v_isSharedCheck_4381_;
goto v_resetjp_4372_;
}
else
{
lean_inc(v_a_4371_);
lean_dec(v___x_4370_);
v___x_4373_ = lean_box(0);
v_isShared_4374_ = v_isSharedCheck_4381_;
goto v_resetjp_4372_;
}
v_resetjp_4372_:
{
uint8_t v___x_4375_; uint8_t v___x_4376_; lean_object* v___x_4377_; lean_object* v___x_4379_; 
v___x_4375_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isAlwaysZero(v_a_4371_);
lean_dec(v_a_4371_);
v___x_4376_ = l_Lean_Bool_toLBool(v___x_4375_);
v___x_4377_ = lean_box(v___x_4376_);
if (v_isShared_4374_ == 0)
{
lean_ctor_set(v___x_4373_, 0, v___x_4377_);
v___x_4379_ = v___x_4373_;
goto v_reusejp_4378_;
}
else
{
lean_object* v_reuseFailAlloc_4380_; 
v_reuseFailAlloc_4380_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4380_, 0, v___x_4377_);
v___x_4379_ = v_reuseFailAlloc_4380_;
goto v_reusejp_4378_;
}
v_reusejp_4378_:
{
return v___x_4379_;
}
}
}
else
{
lean_object* v_a_4382_; lean_object* v___x_4384_; uint8_t v_isShared_4385_; uint8_t v_isSharedCheck_4389_; 
v_a_4382_ = lean_ctor_get(v___x_4370_, 0);
v_isSharedCheck_4389_ = !lean_is_exclusive(v___x_4370_);
if (v_isSharedCheck_4389_ == 0)
{
v___x_4384_ = v___x_4370_;
v_isShared_4385_ = v_isSharedCheck_4389_;
goto v_resetjp_4383_;
}
else
{
lean_inc(v_a_4382_);
lean_dec(v___x_4370_);
v___x_4384_ = lean_box(0);
v_isShared_4385_ = v_isSharedCheck_4389_;
goto v_resetjp_4383_;
}
v_resetjp_4383_:
{
lean_object* v___x_4387_; 
if (v_isShared_4385_ == 0)
{
v___x_4387_ = v___x_4384_;
goto v_reusejp_4386_;
}
else
{
lean_object* v_reuseFailAlloc_4388_; 
v_reuseFailAlloc_4388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4388_, 0, v_a_4382_);
v___x_4387_ = v_reuseFailAlloc_4388_;
goto v_reusejp_4386_;
}
v_reusejp_4386_:
{
return v___x_4387_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp___boxed(lean_object* v_00_u03c3_4410_, lean_object* v_x_4411_, lean_object* v_x_4412_, lean_object* v_a_4413_, lean_object* v_a_4414_, lean_object* v_a_4415_, lean_object* v_a_4416_, lean_object* v_a_4417_){
_start:
{
lean_object* v_res_4418_; 
v_res_4418_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(v_00_u03c3_4410_, v_x_4411_, v_x_4412_, v_a_4413_, v_a_4414_, v_a_4415_, v_a_4416_);
lean_dec(v_a_4416_);
lean_dec_ref(v_a_4415_);
lean_dec(v_a_4414_);
lean_dec_ref(v_a_4413_);
return v_res_4418_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp_spec__0(lean_object* v_00_u03c3_4419_, lean_object* v_a_4420_, lean_object* v_a_4421_){
_start:
{
if (lean_obj_tag(v_a_4420_) == 0)
{
lean_object* v___x_4422_; 
lean_dec_ref(v_00_u03c3_4419_);
v___x_4422_ = l_List_reverse___redArg(v_a_4421_);
return v___x_4422_;
}
else
{
lean_object* v_head_4423_; lean_object* v_tail_4424_; lean_object* v___x_4426_; uint8_t v_isShared_4427_; uint8_t v_isSharedCheck_4438_; 
v_head_4423_ = lean_ctor_get(v_a_4420_, 0);
v_tail_4424_ = lean_ctor_get(v_a_4420_, 1);
v_isSharedCheck_4438_ = !lean_is_exclusive(v_a_4420_);
if (v_isSharedCheck_4438_ == 0)
{
v___x_4426_ = v_a_4420_;
v_isShared_4427_ = v_isSharedCheck_4438_;
goto v_resetjp_4425_;
}
else
{
lean_inc(v_tail_4424_);
lean_inc(v_head_4423_);
lean_dec(v_a_4420_);
v___x_4426_ = lean_box(0);
v_isShared_4427_ = v_isSharedCheck_4438_;
goto v_resetjp_4425_;
}
v_resetjp_4425_:
{
lean_object* v___y_4429_; lean_object* v_paramNames_4434_; lean_object* v_lvls_4435_; uint8_t v___x_4436_; 
v_paramNames_4434_ = lean_ctor_get(v_00_u03c3_4419_, 0);
v_lvls_4435_ = lean_ctor_get(v_00_u03c3_4419_, 1);
v___x_4436_ = l_List_isEmpty___redArg(v_paramNames_4434_);
if (v___x_4436_ == 0)
{
lean_object* v___x_4437_; 
lean_inc(v_lvls_4435_);
lean_inc(v_paramNames_4434_);
v___x_4437_ = l_Lean_Level_instantiateParams(v_head_4423_, v_paramNames_4434_, v_lvls_4435_);
v___y_4429_ = v___x_4437_;
goto v___jp_4428_;
}
else
{
v___y_4429_ = v_head_4423_;
goto v___jp_4428_;
}
v___jp_4428_:
{
lean_object* v___x_4431_; 
if (v_isShared_4427_ == 0)
{
lean_ctor_set(v___x_4426_, 1, v_a_4421_);
lean_ctor_set(v___x_4426_, 0, v___y_4429_);
v___x_4431_ = v___x_4426_;
goto v_reusejp_4430_;
}
else
{
lean_object* v_reuseFailAlloc_4433_; 
v_reuseFailAlloc_4433_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4433_, 0, v___y_4429_);
lean_ctor_set(v_reuseFailAlloc_4433_, 1, v_a_4421_);
v___x_4431_ = v_reuseFailAlloc_4433_;
goto v_reusejp_4430_;
}
v_reusejp_4430_:
{
v_a_4420_ = v_tail_4424_;
v_a_4421_ = v___x_4431_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp(lean_object* v_00_u03c3_4441_, lean_object* v_x_4442_, lean_object* v_x_4443_, lean_object* v_a_4444_, lean_object* v_a_4445_, lean_object* v_a_4446_, lean_object* v_a_4447_){
_start:
{
switch(lean_obj_tag(v_x_4442_))
{
case 4:
{
lean_object* v_declName_4449_; lean_object* v_us_4450_; lean_object* v___y_4452_; lean_object* v_paramNames_4466_; uint8_t v___x_4467_; 
v_declName_4449_ = lean_ctor_get(v_x_4442_, 0);
lean_inc(v_declName_4449_);
v_us_4450_ = lean_ctor_get(v_x_4442_, 1);
lean_inc(v_us_4450_);
lean_dec_ref_known(v_x_4442_, 2);
v_paramNames_4466_ = lean_ctor_get(v_00_u03c3_4441_, 0);
v___x_4467_ = l_List_isEmpty___redArg(v_paramNames_4466_);
if (v___x_4467_ == 0)
{
lean_object* v___x_4468_; lean_object* v___x_4469_; 
v___x_4468_ = lean_box(0);
v___x_4469_ = l_List_mapTR_loop___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp_spec__0(v_00_u03c3_4441_, v_us_4450_, v___x_4468_);
v___y_4452_ = v___x_4469_;
goto v___jp_4451_;
}
else
{
lean_dec_ref(v_00_u03c3_4441_);
v___y_4452_ = v_us_4450_;
goto v___jp_4451_;
}
v___jp_4451_:
{
lean_object* v___x_4453_; 
v___x_4453_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(v_declName_4449_, v___y_4452_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
if (lean_obj_tag(v___x_4453_) == 0)
{
lean_object* v_a_4454_; lean_object* v_fst_4455_; lean_object* v_snd_4456_; lean_object* v___x_4457_; 
v_a_4454_ = lean_ctor_get(v___x_4453_, 0);
lean_inc(v_a_4454_);
lean_dec_ref_known(v___x_4453_, 1);
v_fst_4455_ = lean_ctor_get(v_a_4454_, 0);
lean_inc(v_fst_4455_);
v_snd_4456_ = lean_ctor_get(v_a_4454_, 1);
lean_inc(v_snd_4456_);
lean_dec(v_a_4454_);
v___x_4457_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(v_snd_4456_, v_fst_4455_, v_x_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
return v___x_4457_;
}
else
{
lean_object* v_a_4458_; lean_object* v___x_4460_; uint8_t v_isShared_4461_; uint8_t v_isSharedCheck_4465_; 
lean_dec(v_x_4443_);
v_a_4458_ = lean_ctor_get(v___x_4453_, 0);
v_isSharedCheck_4465_ = !lean_is_exclusive(v___x_4453_);
if (v_isSharedCheck_4465_ == 0)
{
v___x_4460_ = v___x_4453_;
v_isShared_4461_ = v_isSharedCheck_4465_;
goto v_resetjp_4459_;
}
else
{
lean_inc(v_a_4458_);
lean_dec(v___x_4453_);
v___x_4460_ = lean_box(0);
v_isShared_4461_ = v_isSharedCheck_4465_;
goto v_resetjp_4459_;
}
v_resetjp_4459_:
{
lean_object* v___x_4463_; 
if (v_isShared_4461_ == 0)
{
v___x_4463_ = v___x_4460_;
goto v_reusejp_4462_;
}
else
{
lean_object* v_reuseFailAlloc_4464_; 
v_reuseFailAlloc_4464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4464_, 0, v_a_4458_);
v___x_4463_ = v_reuseFailAlloc_4464_;
goto v_reusejp_4462_;
}
v_reusejp_4462_:
{
return v___x_4463_;
}
}
}
}
}
case 1:
{
lean_object* v_fvarId_4470_; lean_object* v___x_4471_; 
lean_dec_ref(v_00_u03c3_4441_);
v_fvarId_4470_ = lean_ctor_get(v_x_4442_, 0);
lean_inc(v_fvarId_4470_);
lean_dec_ref_known(v_x_4442_, 1);
v___x_4471_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_4470_, v_a_4444_, v_a_4446_, v_a_4447_);
if (lean_obj_tag(v___x_4471_) == 0)
{
lean_object* v_a_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; 
v_a_4472_ = lean_ctor_get(v___x_4471_, 0);
lean_inc(v_a_4472_);
lean_dec_ref_known(v___x_4471_, 1);
v___x_4473_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_4474_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(v___x_4473_, v_a_4472_, v_x_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
return v___x_4474_;
}
else
{
lean_object* v_a_4475_; lean_object* v___x_4477_; uint8_t v_isShared_4478_; uint8_t v_isSharedCheck_4482_; 
lean_dec(v_x_4443_);
v_a_4475_ = lean_ctor_get(v___x_4471_, 0);
v_isSharedCheck_4482_ = !lean_is_exclusive(v___x_4471_);
if (v_isSharedCheck_4482_ == 0)
{
v___x_4477_ = v___x_4471_;
v_isShared_4478_ = v_isSharedCheck_4482_;
goto v_resetjp_4476_;
}
else
{
lean_inc(v_a_4475_);
lean_dec(v___x_4471_);
v___x_4477_ = lean_box(0);
v_isShared_4478_ = v_isSharedCheck_4482_;
goto v_resetjp_4476_;
}
v_resetjp_4476_:
{
lean_object* v___x_4480_; 
if (v_isShared_4478_ == 0)
{
v___x_4480_ = v___x_4477_;
goto v_reusejp_4479_;
}
else
{
lean_object* v_reuseFailAlloc_4481_; 
v_reuseFailAlloc_4481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4481_, 0, v_a_4475_);
v___x_4480_ = v_reuseFailAlloc_4481_;
goto v_reusejp_4479_;
}
v_reusejp_4479_:
{
return v___x_4480_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_4483_; lean_object* v___x_4484_; 
lean_dec_ref(v_00_u03c3_4441_);
v_mvarId_4483_ = lean_ctor_get(v_x_4442_, 0);
lean_inc(v_mvarId_4483_);
lean_dec_ref_known(v_x_4442_, 1);
v___x_4484_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(v_mvarId_4483_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
if (lean_obj_tag(v___x_4484_) == 0)
{
lean_object* v_a_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; 
v_a_4485_ = lean_ctor_get(v___x_4484_, 0);
lean_inc(v_a_4485_);
lean_dec_ref_known(v___x_4484_, 1);
v___x_4486_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_4487_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(v___x_4486_, v_a_4485_, v_x_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
return v___x_4487_;
}
else
{
lean_object* v_a_4488_; lean_object* v___x_4490_; uint8_t v_isShared_4491_; uint8_t v_isSharedCheck_4495_; 
lean_dec(v_x_4443_);
v_a_4488_ = lean_ctor_get(v___x_4484_, 0);
v_isSharedCheck_4495_ = !lean_is_exclusive(v___x_4484_);
if (v_isSharedCheck_4495_ == 0)
{
v___x_4490_ = v___x_4484_;
v_isShared_4491_ = v_isSharedCheck_4495_;
goto v_resetjp_4489_;
}
else
{
lean_inc(v_a_4488_);
lean_dec(v___x_4484_);
v___x_4490_ = lean_box(0);
v_isShared_4491_ = v_isSharedCheck_4495_;
goto v_resetjp_4489_;
}
v_resetjp_4489_:
{
lean_object* v___x_4493_; 
if (v_isShared_4491_ == 0)
{
v___x_4493_ = v___x_4490_;
goto v_reusejp_4492_;
}
else
{
lean_object* v_reuseFailAlloc_4494_; 
v_reuseFailAlloc_4494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4494_, 0, v_a_4488_);
v___x_4493_ = v_reuseFailAlloc_4494_;
goto v_reusejp_4492_;
}
v_reusejp_4492_:
{
return v___x_4493_;
}
}
}
}
case 5:
{
lean_object* v_fn_4496_; lean_object* v___x_4497_; lean_object* v___x_4498_; 
v_fn_4496_ = lean_ctor_get(v_x_4442_, 0);
lean_inc_ref(v_fn_4496_);
lean_dec_ref_known(v_x_4442_, 2);
v___x_4497_ = lean_unsigned_to_nat(1u);
v___x_4498_ = lean_nat_add(v_x_4443_, v___x_4497_);
lean_dec(v_x_4443_);
v_x_4442_ = v_fn_4496_;
v_x_4443_ = v___x_4498_;
goto _start;
}
case 10:
{
lean_object* v_expr_4500_; 
v_expr_4500_ = lean_ctor_get(v_x_4442_, 1);
lean_inc_ref(v_expr_4500_);
lean_dec_ref_known(v_x_4442_, 2);
v_x_4442_ = v_expr_4500_;
goto _start;
}
case 8:
{
lean_object* v_body_4502_; 
v_body_4502_ = lean_ctor_get(v_x_4442_, 3);
lean_inc_ref(v_body_4502_);
lean_dec_ref_known(v_x_4442_, 4);
v_x_4442_ = v_body_4502_;
goto _start;
}
case 6:
{
lean_object* v_body_4504_; lean_object* v_zero_4505_; uint8_t v_isZero_4506_; 
v_body_4504_ = lean_ctor_get(v_x_4442_, 2);
lean_inc_ref(v_body_4504_);
lean_dec_ref_known(v_x_4442_, 3);
v_zero_4505_ = lean_unsigned_to_nat(0u);
v_isZero_4506_ = lean_nat_dec_eq(v_x_4443_, v_zero_4505_);
if (v_isZero_4506_ == 1)
{
uint8_t v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; 
lean_dec_ref(v_body_4504_);
lean_dec(v_x_4443_);
lean_dec_ref(v_00_u03c3_4441_);
v___x_4507_ = 0;
v___x_4508_ = lean_box(v___x_4507_);
v___x_4509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4509_, 0, v___x_4508_);
return v___x_4509_;
}
else
{
lean_object* v_one_4510_; lean_object* v_n_4511_; 
v_one_4510_ = lean_unsigned_to_nat(1u);
v_n_4511_ = lean_nat_sub(v_x_4443_, v_one_4510_);
lean_dec(v_x_4443_);
v_x_4442_ = v_body_4504_;
v_x_4443_ = v_n_4511_;
goto _start;
}
}
default: 
{
uint8_t v___x_4513_; lean_object* v___x_4514_; lean_object* v___x_4515_; 
lean_dec(v_x_4443_);
lean_dec_ref(v_x_4442_);
lean_dec_ref(v_00_u03c3_4441_);
v___x_4513_ = 2;
v___x_4514_ = lean_box(v___x_4513_);
v___x_4515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4515_, 0, v___x_4514_);
return v___x_4515_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___boxed(lean_object* v_00_u03c3_4516_, lean_object* v_x_4517_, lean_object* v_x_4518_, lean_object* v_a_4519_, lean_object* v_a_4520_, lean_object* v_a_4521_, lean_object* v_a_4522_, lean_object* v_a_4523_){
_start:
{
lean_object* v_res_4524_; 
v_res_4524_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp(v_00_u03c3_4516_, v_x_4517_, v_x_4518_, v_a_4519_, v_a_4520_, v_a_4521_, v_a_4522_);
lean_dec(v_a_4522_);
lean_dec_ref(v_a_4521_);
lean_dec(v_a_4520_);
lean_dec_ref(v_a_4519_);
return v_res_4524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickCore(lean_object* v_00_u03c3_4525_, lean_object* v_x_4526_, lean_object* v_a_4527_, lean_object* v_a_4528_, lean_object* v_a_4529_, lean_object* v_a_4530_){
_start:
{
switch(lean_obj_tag(v_x_4526_))
{
case 1:
{
lean_object* v_fvarId_4532_; lean_object* v___x_4533_; 
lean_dec_ref(v_00_u03c3_4525_);
v_fvarId_4532_ = lean_ctor_get(v_x_4526_, 0);
lean_inc(v_fvarId_4532_);
lean_dec_ref_known(v_x_4526_, 1);
v___x_4533_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_4532_, v_a_4527_, v_a_4529_, v_a_4530_);
if (lean_obj_tag(v___x_4533_) == 0)
{
lean_object* v_a_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; 
v_a_4534_ = lean_ctor_get(v___x_4533_, 0);
lean_inc(v_a_4534_);
lean_dec_ref_known(v___x_4533_, 1);
v___x_4535_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_4536_ = lean_unsigned_to_nat(0u);
v___x_4537_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(v___x_4535_, v_a_4534_, v___x_4536_, v_a_4527_, v_a_4528_, v_a_4529_, v_a_4530_);
return v___x_4537_;
}
else
{
lean_object* v_a_4538_; lean_object* v___x_4540_; uint8_t v_isShared_4541_; uint8_t v_isSharedCheck_4545_; 
v_a_4538_ = lean_ctor_get(v___x_4533_, 0);
v_isSharedCheck_4545_ = !lean_is_exclusive(v___x_4533_);
if (v_isSharedCheck_4545_ == 0)
{
v___x_4540_ = v___x_4533_;
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
else
{
lean_inc(v_a_4538_);
lean_dec(v___x_4533_);
v___x_4540_ = lean_box(0);
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
v_resetjp_4539_:
{
lean_object* v___x_4543_; 
if (v_isShared_4541_ == 0)
{
v___x_4543_ = v___x_4540_;
goto v_reusejp_4542_;
}
else
{
lean_object* v_reuseFailAlloc_4544_; 
v_reuseFailAlloc_4544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4544_, 0, v_a_4538_);
v___x_4543_ = v_reuseFailAlloc_4544_;
goto v_reusejp_4542_;
}
v_reusejp_4542_:
{
return v___x_4543_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_4546_; lean_object* v___x_4547_; 
lean_dec_ref(v_00_u03c3_4525_);
v_mvarId_4546_ = lean_ctor_get(v_x_4526_, 0);
lean_inc(v_mvarId_4546_);
lean_dec_ref_known(v_x_4526_, 1);
v___x_4547_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(v_mvarId_4546_, v_a_4527_, v_a_4528_, v_a_4529_, v_a_4530_);
if (lean_obj_tag(v___x_4547_) == 0)
{
lean_object* v_a_4548_; lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4551_; 
v_a_4548_ = lean_ctor_get(v___x_4547_, 0);
lean_inc(v_a_4548_);
lean_dec_ref_known(v___x_4547_, 1);
v___x_4549_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_4550_ = lean_unsigned_to_nat(0u);
v___x_4551_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(v___x_4549_, v_a_4548_, v___x_4550_, v_a_4527_, v_a_4528_, v_a_4529_, v_a_4530_);
return v___x_4551_;
}
else
{
lean_object* v_a_4552_; lean_object* v___x_4554_; uint8_t v_isShared_4555_; uint8_t v_isSharedCheck_4559_; 
v_a_4552_ = lean_ctor_get(v___x_4547_, 0);
v_isSharedCheck_4559_ = !lean_is_exclusive(v___x_4547_);
if (v_isSharedCheck_4559_ == 0)
{
v___x_4554_ = v___x_4547_;
v_isShared_4555_ = v_isSharedCheck_4559_;
goto v_resetjp_4553_;
}
else
{
lean_inc(v_a_4552_);
lean_dec(v___x_4547_);
v___x_4554_ = lean_box(0);
v_isShared_4555_ = v_isSharedCheck_4559_;
goto v_resetjp_4553_;
}
v_resetjp_4553_:
{
lean_object* v___x_4557_; 
if (v_isShared_4555_ == 0)
{
v___x_4557_ = v___x_4554_;
goto v_reusejp_4556_;
}
else
{
lean_object* v_reuseFailAlloc_4558_; 
v_reuseFailAlloc_4558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4558_, 0, v_a_4552_);
v___x_4557_ = v_reuseFailAlloc_4558_;
goto v_reusejp_4556_;
}
v_reusejp_4556_:
{
return v___x_4557_;
}
}
}
}
case 3:
{
uint8_t v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; 
lean_dec_ref_known(v_x_4526_, 1);
lean_dec_ref(v_00_u03c3_4525_);
v___x_4560_ = 0;
v___x_4561_ = lean_box(v___x_4560_);
v___x_4562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4562_, 0, v___x_4561_);
return v___x_4562_;
}
case 4:
{
lean_object* v_declName_4563_; lean_object* v_us_4564_; lean_object* v___y_4566_; lean_object* v_paramNames_4581_; uint8_t v___x_4582_; 
v_declName_4563_ = lean_ctor_get(v_x_4526_, 0);
lean_inc(v_declName_4563_);
v_us_4564_ = lean_ctor_get(v_x_4526_, 1);
lean_inc(v_us_4564_);
lean_dec_ref_known(v_x_4526_, 2);
v_paramNames_4581_ = lean_ctor_get(v_00_u03c3_4525_, 0);
v___x_4582_ = l_List_isEmpty___redArg(v_paramNames_4581_);
if (v___x_4582_ == 0)
{
lean_object* v___x_4583_; lean_object* v___x_4584_; 
v___x_4583_ = lean_box(0);
v___x_4584_ = l_List_mapTR_loop___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp_spec__0(v_00_u03c3_4525_, v_us_4564_, v___x_4583_);
v___y_4566_ = v___x_4584_;
goto v___jp_4565_;
}
else
{
lean_dec_ref(v_00_u03c3_4525_);
v___y_4566_ = v_us_4564_;
goto v___jp_4565_;
}
v___jp_4565_:
{
lean_object* v___x_4567_; 
v___x_4567_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(v_declName_4563_, v___y_4566_, v_a_4527_, v_a_4528_, v_a_4529_, v_a_4530_);
if (lean_obj_tag(v___x_4567_) == 0)
{
lean_object* v_a_4568_; lean_object* v_fst_4569_; lean_object* v_snd_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; 
v_a_4568_ = lean_ctor_get(v___x_4567_, 0);
lean_inc(v_a_4568_);
lean_dec_ref_known(v___x_4567_, 1);
v_fst_4569_ = lean_ctor_get(v_a_4568_, 0);
lean_inc(v_fst_4569_);
v_snd_4570_ = lean_ctor_get(v_a_4568_, 1);
lean_inc(v_snd_4570_);
lean_dec(v_a_4568_);
v___x_4571_ = lean_unsigned_to_nat(0u);
v___x_4572_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp(v_snd_4570_, v_fst_4569_, v___x_4571_, v_a_4527_, v_a_4528_, v_a_4529_, v_a_4530_);
return v___x_4572_;
}
else
{
lean_object* v_a_4573_; lean_object* v___x_4575_; uint8_t v_isShared_4576_; uint8_t v_isSharedCheck_4580_; 
v_a_4573_ = lean_ctor_get(v___x_4567_, 0);
v_isSharedCheck_4580_ = !lean_is_exclusive(v___x_4567_);
if (v_isSharedCheck_4580_ == 0)
{
v___x_4575_ = v___x_4567_;
v_isShared_4576_ = v_isSharedCheck_4580_;
goto v_resetjp_4574_;
}
else
{
lean_inc(v_a_4573_);
lean_dec(v___x_4567_);
v___x_4575_ = lean_box(0);
v_isShared_4576_ = v_isSharedCheck_4580_;
goto v_resetjp_4574_;
}
v_resetjp_4574_:
{
lean_object* v___x_4578_; 
if (v_isShared_4576_ == 0)
{
v___x_4578_ = v___x_4575_;
goto v_reusejp_4577_;
}
else
{
lean_object* v_reuseFailAlloc_4579_; 
v_reuseFailAlloc_4579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4579_, 0, v_a_4573_);
v___x_4578_ = v_reuseFailAlloc_4579_;
goto v_reusejp_4577_;
}
v_reusejp_4577_:
{
return v___x_4578_;
}
}
}
}
}
case 5:
{
lean_object* v_fn_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; 
v_fn_4585_ = lean_ctor_get(v_x_4526_, 0);
lean_inc_ref(v_fn_4585_);
lean_dec_ref_known(v_x_4526_, 2);
v___x_4586_ = lean_unsigned_to_nat(1u);
v___x_4587_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp(v_00_u03c3_4525_, v_fn_4585_, v___x_4586_, v_a_4527_, v_a_4528_, v_a_4529_, v_a_4530_);
return v___x_4587_;
}
case 6:
{
uint8_t v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; 
lean_dec_ref_known(v_x_4526_, 3);
lean_dec_ref(v_00_u03c3_4525_);
v___x_4588_ = 0;
v___x_4589_ = lean_box(v___x_4588_);
v___x_4590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4590_, 0, v___x_4589_);
return v___x_4590_;
}
case 7:
{
lean_object* v_body_4591_; 
v_body_4591_ = lean_ctor_get(v_x_4526_, 2);
lean_inc_ref(v_body_4591_);
lean_dec_ref_known(v_x_4526_, 3);
v_x_4526_ = v_body_4591_;
goto _start;
}
case 8:
{
lean_object* v_body_4593_; 
v_body_4593_ = lean_ctor_get(v_x_4526_, 3);
lean_inc_ref(v_body_4593_);
lean_dec_ref_known(v_x_4526_, 4);
v_x_4526_ = v_body_4593_;
goto _start;
}
case 9:
{
uint8_t v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; 
lean_dec_ref_known(v_x_4526_, 1);
lean_dec_ref(v_00_u03c3_4525_);
v___x_4595_ = 0;
v___x_4596_ = lean_box(v___x_4595_);
v___x_4597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4597_, 0, v___x_4596_);
return v___x_4597_;
}
case 10:
{
lean_object* v_expr_4598_; 
v_expr_4598_ = lean_ctor_get(v_x_4526_, 1);
lean_inc_ref(v_expr_4598_);
lean_dec_ref_known(v_x_4526_, 2);
v_x_4526_ = v_expr_4598_;
goto _start;
}
default: 
{
uint8_t v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; 
lean_dec_ref(v_x_4526_);
lean_dec_ref(v_00_u03c3_4525_);
v___x_4600_ = 2;
v___x_4601_ = lean_box(v___x_4600_);
v___x_4602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4602_, 0, v___x_4601_);
return v___x_4602_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickCore___boxed(lean_object* v_00_u03c3_4603_, lean_object* v_x_4604_, lean_object* v_a_4605_, lean_object* v_a_4606_, lean_object* v_a_4607_, lean_object* v_a_4608_, lean_object* v_a_4609_){
_start:
{
lean_object* v_res_4610_; 
v_res_4610_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickCore(v_00_u03c3_4603_, v_x_4604_, v_a_4605_, v_a_4606_, v_a_4607_, v_a_4608_);
lean_dec(v_a_4608_);
lean_dec_ref(v_a_4607_);
lean_dec(v_a_4606_);
lean_dec_ref(v_a_4605_);
return v_res_4610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isPropQuick(lean_object* v_e_4611_, lean_object* v_a_4612_, lean_object* v_a_4613_, lean_object* v_a_4614_, lean_object* v_a_4615_){
_start:
{
lean_object* v___x_4617_; lean_object* v___x_4618_; 
v___x_4617_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_4618_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickCore(v___x_4617_, v_e_4611_, v_a_4612_, v_a_4613_, v_a_4614_, v_a_4615_);
return v___x_4618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isPropQuick___boxed(lean_object* v_e_4619_, lean_object* v_a_4620_, lean_object* v_a_4621_, lean_object* v_a_4622_, lean_object* v_a_4623_, lean_object* v_a_4624_){
_start:
{
lean_object* v_res_4625_; 
v_res_4625_ = l_Lean_Meta_isPropQuick(v_e_4619_, v_a_4620_, v_a_4621_, v_a_4622_, v_a_4623_);
lean_dec(v_a_4623_);
lean_dec_ref(v_a_4622_);
lean_dec(v_a_4621_);
lean_dec_ref(v_a_4620_);
return v_res_4625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isProp(lean_object* v_e_4626_, lean_object* v_a_4627_, lean_object* v_a_4628_, lean_object* v_a_4629_, lean_object* v_a_4630_){
_start:
{
lean_object* v___x_4632_; 
lean_inc_ref(v_e_4626_);
v___x_4632_ = l_Lean_Meta_isPropQuick(v_e_4626_, v_a_4627_, v_a_4628_, v_a_4629_, v_a_4630_);
if (lean_obj_tag(v___x_4632_) == 0)
{
lean_object* v_a_4633_; lean_object* v___x_4635_; uint8_t v_isShared_4636_; uint8_t v_isSharedCheck_4689_; 
v_a_4633_ = lean_ctor_get(v___x_4632_, 0);
v_isSharedCheck_4689_ = !lean_is_exclusive(v___x_4632_);
if (v_isSharedCheck_4689_ == 0)
{
v___x_4635_ = v___x_4632_;
v_isShared_4636_ = v_isSharedCheck_4689_;
goto v_resetjp_4634_;
}
else
{
lean_inc(v_a_4633_);
lean_dec(v___x_4632_);
v___x_4635_ = lean_box(0);
v_isShared_4636_ = v_isSharedCheck_4689_;
goto v_resetjp_4634_;
}
v_resetjp_4634_:
{
uint8_t v___x_4637_; 
v___x_4637_ = lean_unbox(v_a_4633_);
lean_dec(v_a_4633_);
switch(v___x_4637_)
{
case 0:
{
uint8_t v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4641_; 
lean_dec_ref(v_e_4626_);
v___x_4638_ = 0;
v___x_4639_ = lean_box(v___x_4638_);
if (v_isShared_4636_ == 0)
{
lean_ctor_set(v___x_4635_, 0, v___x_4639_);
v___x_4641_ = v___x_4635_;
goto v_reusejp_4640_;
}
else
{
lean_object* v_reuseFailAlloc_4642_; 
v_reuseFailAlloc_4642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4642_, 0, v___x_4639_);
v___x_4641_ = v_reuseFailAlloc_4642_;
goto v_reusejp_4640_;
}
v_reusejp_4640_:
{
return v___x_4641_;
}
}
case 1:
{
uint8_t v___x_4643_; lean_object* v___x_4644_; lean_object* v___x_4646_; 
lean_dec_ref(v_e_4626_);
v___x_4643_ = 1;
v___x_4644_ = lean_box(v___x_4643_);
if (v_isShared_4636_ == 0)
{
lean_ctor_set(v___x_4635_, 0, v___x_4644_);
v___x_4646_ = v___x_4635_;
goto v_reusejp_4645_;
}
else
{
lean_object* v_reuseFailAlloc_4647_; 
v_reuseFailAlloc_4647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4647_, 0, v___x_4644_);
v___x_4646_ = v_reuseFailAlloc_4647_;
goto v_reusejp_4645_;
}
v_reusejp_4645_:
{
return v___x_4646_;
}
}
default: 
{
lean_object* v___x_4648_; 
lean_del_object(v___x_4635_);
v___x_4648_ = lean_infer_type(v_e_4626_, v_a_4627_, v_a_4628_, v_a_4629_, v_a_4630_);
if (lean_obj_tag(v___x_4648_) == 0)
{
lean_object* v_a_4649_; lean_object* v___x_4650_; 
v_a_4649_ = lean_ctor_get(v___x_4648_, 0);
lean_inc(v_a_4649_);
lean_dec_ref_known(v___x_4648_, 1);
v___x_4650_ = l_Lean_Meta_whnfD(v_a_4649_, v_a_4627_, v_a_4628_, v_a_4629_, v_a_4630_);
if (lean_obj_tag(v___x_4650_) == 0)
{
lean_object* v_a_4651_; lean_object* v___x_4653_; uint8_t v_isShared_4654_; uint8_t v_isSharedCheck_4672_; 
v_a_4651_ = lean_ctor_get(v___x_4650_, 0);
v_isSharedCheck_4672_ = !lean_is_exclusive(v___x_4650_);
if (v_isSharedCheck_4672_ == 0)
{
v___x_4653_ = v___x_4650_;
v_isShared_4654_ = v_isSharedCheck_4672_;
goto v_resetjp_4652_;
}
else
{
lean_inc(v_a_4651_);
lean_dec(v___x_4650_);
v___x_4653_ = lean_box(0);
v_isShared_4654_ = v_isSharedCheck_4672_;
goto v_resetjp_4652_;
}
v_resetjp_4652_:
{
if (lean_obj_tag(v_a_4651_) == 3)
{
lean_object* v_u_4655_; lean_object* v___x_4656_; lean_object* v_a_4657_; lean_object* v___x_4659_; uint8_t v_isShared_4660_; uint8_t v_isSharedCheck_4666_; 
lean_del_object(v___x_4653_);
v_u_4655_ = lean_ctor_get(v_a_4651_, 0);
lean_inc(v_u_4655_);
lean_dec_ref_known(v_a_4651_, 1);
v___x_4656_ = l_Lean_instantiateLevelMVars___at___00__private_Lean_Meta_InferType_0__Lean_Meta_isArrowProp_spec__0___redArg(v_u_4655_, v_a_4628_);
v_a_4657_ = lean_ctor_get(v___x_4656_, 0);
v_isSharedCheck_4666_ = !lean_is_exclusive(v___x_4656_);
if (v_isSharedCheck_4666_ == 0)
{
v___x_4659_ = v___x_4656_;
v_isShared_4660_ = v_isSharedCheck_4666_;
goto v_resetjp_4658_;
}
else
{
lean_inc(v_a_4657_);
lean_dec(v___x_4656_);
v___x_4659_ = lean_box(0);
v_isShared_4660_ = v_isSharedCheck_4666_;
goto v_resetjp_4658_;
}
v_resetjp_4658_:
{
uint8_t v___x_4661_; lean_object* v___x_4662_; lean_object* v___x_4664_; 
v___x_4661_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isAlwaysZero(v_a_4657_);
lean_dec(v_a_4657_);
v___x_4662_ = lean_box(v___x_4661_);
if (v_isShared_4660_ == 0)
{
lean_ctor_set(v___x_4659_, 0, v___x_4662_);
v___x_4664_ = v___x_4659_;
goto v_reusejp_4663_;
}
else
{
lean_object* v_reuseFailAlloc_4665_; 
v_reuseFailAlloc_4665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4665_, 0, v___x_4662_);
v___x_4664_ = v_reuseFailAlloc_4665_;
goto v_reusejp_4663_;
}
v_reusejp_4663_:
{
return v___x_4664_;
}
}
}
else
{
uint8_t v___x_4667_; lean_object* v___x_4668_; lean_object* v___x_4670_; 
lean_dec(v_a_4651_);
v___x_4667_ = 0;
v___x_4668_ = lean_box(v___x_4667_);
if (v_isShared_4654_ == 0)
{
lean_ctor_set(v___x_4653_, 0, v___x_4668_);
v___x_4670_ = v___x_4653_;
goto v_reusejp_4669_;
}
else
{
lean_object* v_reuseFailAlloc_4671_; 
v_reuseFailAlloc_4671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4671_, 0, v___x_4668_);
v___x_4670_ = v_reuseFailAlloc_4671_;
goto v_reusejp_4669_;
}
v_reusejp_4669_:
{
return v___x_4670_;
}
}
}
}
else
{
lean_object* v_a_4673_; lean_object* v___x_4675_; uint8_t v_isShared_4676_; uint8_t v_isSharedCheck_4680_; 
v_a_4673_ = lean_ctor_get(v___x_4650_, 0);
v_isSharedCheck_4680_ = !lean_is_exclusive(v___x_4650_);
if (v_isSharedCheck_4680_ == 0)
{
v___x_4675_ = v___x_4650_;
v_isShared_4676_ = v_isSharedCheck_4680_;
goto v_resetjp_4674_;
}
else
{
lean_inc(v_a_4673_);
lean_dec(v___x_4650_);
v___x_4675_ = lean_box(0);
v_isShared_4676_ = v_isSharedCheck_4680_;
goto v_resetjp_4674_;
}
v_resetjp_4674_:
{
lean_object* v___x_4678_; 
if (v_isShared_4676_ == 0)
{
v___x_4678_ = v___x_4675_;
goto v_reusejp_4677_;
}
else
{
lean_object* v_reuseFailAlloc_4679_; 
v_reuseFailAlloc_4679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4679_, 0, v_a_4673_);
v___x_4678_ = v_reuseFailAlloc_4679_;
goto v_reusejp_4677_;
}
v_reusejp_4677_:
{
return v___x_4678_;
}
}
}
}
else
{
lean_object* v_a_4681_; lean_object* v___x_4683_; uint8_t v_isShared_4684_; uint8_t v_isSharedCheck_4688_; 
v_a_4681_ = lean_ctor_get(v___x_4648_, 0);
v_isSharedCheck_4688_ = !lean_is_exclusive(v___x_4648_);
if (v_isSharedCheck_4688_ == 0)
{
v___x_4683_ = v___x_4648_;
v_isShared_4684_ = v_isSharedCheck_4688_;
goto v_resetjp_4682_;
}
else
{
lean_inc(v_a_4681_);
lean_dec(v___x_4648_);
v___x_4683_ = lean_box(0);
v_isShared_4684_ = v_isSharedCheck_4688_;
goto v_resetjp_4682_;
}
v_resetjp_4682_:
{
lean_object* v___x_4686_; 
if (v_isShared_4684_ == 0)
{
v___x_4686_ = v___x_4683_;
goto v_reusejp_4685_;
}
else
{
lean_object* v_reuseFailAlloc_4687_; 
v_reuseFailAlloc_4687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4687_, 0, v_a_4681_);
v___x_4686_ = v_reuseFailAlloc_4687_;
goto v_reusejp_4685_;
}
v_reusejp_4685_:
{
return v___x_4686_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4690_; lean_object* v___x_4692_; uint8_t v_isShared_4693_; uint8_t v_isSharedCheck_4697_; 
lean_dec_ref(v_e_4626_);
v_a_4690_ = lean_ctor_get(v___x_4632_, 0);
v_isSharedCheck_4697_ = !lean_is_exclusive(v___x_4632_);
if (v_isSharedCheck_4697_ == 0)
{
v___x_4692_ = v___x_4632_;
v_isShared_4693_ = v_isSharedCheck_4697_;
goto v_resetjp_4691_;
}
else
{
lean_inc(v_a_4690_);
lean_dec(v___x_4632_);
v___x_4692_ = lean_box(0);
v_isShared_4693_ = v_isSharedCheck_4697_;
goto v_resetjp_4691_;
}
v_resetjp_4691_:
{
lean_object* v___x_4695_; 
if (v_isShared_4693_ == 0)
{
v___x_4695_ = v___x_4692_;
goto v_reusejp_4694_;
}
else
{
lean_object* v_reuseFailAlloc_4696_; 
v_reuseFailAlloc_4696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4696_, 0, v_a_4690_);
v___x_4695_ = v_reuseFailAlloc_4696_;
goto v_reusejp_4694_;
}
v_reusejp_4694_:
{
return v___x_4695_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isProp___boxed(lean_object* v_e_4698_, lean_object* v_a_4699_, lean_object* v_a_4700_, lean_object* v_a_4701_, lean_object* v_a_4702_, lean_object* v_a_4703_){
_start:
{
lean_object* v_res_4704_; 
v_res_4704_ = l_Lean_Meta_isProp(v_e_4698_, v_a_4699_, v_a_4700_, v_a_4701_, v_a_4702_);
lean_dec(v_a_4702_);
lean_dec_ref(v_a_4701_);
lean_dec(v_a_4700_);
lean_dec_ref(v_a_4699_);
return v_res_4704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_toleratesMistypedInstanceType(lean_object* v_className_4705_, lean_object* v_type_4706_, lean_object* v_a_4707_, lean_object* v_a_4708_, lean_object* v_a_4709_, lean_object* v_a_4710_){
_start:
{
lean_object* v___x_4712_; lean_object* v_env_4713_; lean_object* v___x_4714_; 
v___x_4712_ = lean_st_ref_get(v_a_4710_);
v_env_4713_ = lean_ctor_get(v___x_4712_, 0);
lean_inc_ref(v_env_4713_);
lean_dec(v___x_4712_);
v___x_4714_ = l_Lean_Meta_isProp(v_type_4706_, v_a_4707_, v_a_4708_, v_a_4709_, v_a_4710_);
if (lean_obj_tag(v___x_4714_) == 0)
{
uint8_t v___x_4715_; 
v___x_4715_ = l_Lean_toleratesMistypedInstances(v_env_4713_, v_className_4705_);
if (v___x_4715_ == 0)
{
return v___x_4714_;
}
else
{
lean_object* v___x_4717_; uint8_t v_isShared_4718_; uint8_t v_isSharedCheck_4723_; 
v_isSharedCheck_4723_ = !lean_is_exclusive(v___x_4714_);
if (v_isSharedCheck_4723_ == 0)
{
lean_object* v_unused_4724_; 
v_unused_4724_ = lean_ctor_get(v___x_4714_, 0);
lean_dec(v_unused_4724_);
v___x_4717_ = v___x_4714_;
v_isShared_4718_ = v_isSharedCheck_4723_;
goto v_resetjp_4716_;
}
else
{
lean_dec(v___x_4714_);
v___x_4717_ = lean_box(0);
v_isShared_4718_ = v_isSharedCheck_4723_;
goto v_resetjp_4716_;
}
v_resetjp_4716_:
{
lean_object* v___x_4719_; lean_object* v___x_4721_; 
v___x_4719_ = lean_box(v___x_4715_);
if (v_isShared_4718_ == 0)
{
lean_ctor_set(v___x_4717_, 0, v___x_4719_);
v___x_4721_ = v___x_4717_;
goto v_reusejp_4720_;
}
else
{
lean_object* v_reuseFailAlloc_4722_; 
v_reuseFailAlloc_4722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4722_, 0, v___x_4719_);
v___x_4721_ = v_reuseFailAlloc_4722_;
goto v_reusejp_4720_;
}
v_reusejp_4720_:
{
return v___x_4721_;
}
}
}
}
else
{
lean_dec_ref(v_env_4713_);
return v___x_4714_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_toleratesMistypedInstanceType___boxed(lean_object* v_className_4725_, lean_object* v_type_4726_, lean_object* v_a_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_, lean_object* v_a_4730_, lean_object* v_a_4731_){
_start:
{
lean_object* v_res_4732_; 
v_res_4732_ = l_Lean_Meta_toleratesMistypedInstanceType(v_className_4725_, v_type_4726_, v_a_4727_, v_a_4728_, v_a_4729_, v_a_4730_);
lean_dec(v_a_4730_);
lean_dec_ref(v_a_4729_);
lean_dec(v_a_4728_);
lean_dec_ref(v_a_4727_);
lean_dec(v_className_4725_);
return v_res_4732_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorIdx___impl(lean_object* v_x_4733_){
_start:
{
lean_object* v___x_4734_; 
v___x_4734_ = lean_obj_tag_nat(v_x_4733_);
return v___x_4734_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorIdx___impl___boxed(lean_object* v_x_4735_){
_start:
{
lean_object* v_res_4736_; 
v_res_4736_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorIdx___impl(v_x_4735_);
lean_dec(v_x_4735_);
return v_res_4736_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(lean_object* v_t_4737_, lean_object* v_k_4738_){
_start:
{
if (lean_obj_tag(v_t_4737_) == 3)
{
lean_object* v_idx_4739_; lean_object* v_numArgs_4740_; lean_object* v___x_4741_; 
v_idx_4739_ = lean_ctor_get(v_t_4737_, 0);
lean_inc(v_idx_4739_);
v_numArgs_4740_ = lean_ctor_get(v_t_4737_, 1);
lean_inc(v_numArgs_4740_);
lean_dec_ref_known(v_t_4737_, 2);
v___x_4741_ = lean_apply_2(v_k_4738_, v_idx_4739_, v_numArgs_4740_);
return v___x_4741_;
}
else
{
lean_dec(v_t_4737_);
return v_k_4738_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim(lean_object* v_motive_4742_, lean_object* v_ctorIdx_4743_, lean_object* v_t_4744_, lean_object* v_h_4745_, lean_object* v_k_4746_){
_start:
{
lean_object* v___x_4747_; 
v___x_4747_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4744_, v_k_4746_);
return v___x_4747_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___boxed(lean_object* v_motive_4748_, lean_object* v_ctorIdx_4749_, lean_object* v_t_4750_, lean_object* v_h_4751_, lean_object* v_k_4752_){
_start:
{
lean_object* v_res_4753_; 
v_res_4753_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim(v_motive_4748_, v_ctorIdx_4749_, v_t_4750_, v_h_4751_, v_k_4752_);
lean_dec(v_ctorIdx_4749_);
return v_res_4753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_false_elim___redArg(lean_object* v_t_4754_, lean_object* v_false_4755_){
_start:
{
lean_object* v___x_4756_; 
v___x_4756_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4754_, v_false_4755_);
return v___x_4756_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_false_elim(lean_object* v_motive_4757_, lean_object* v_t_4758_, lean_object* v_h_4759_, lean_object* v_false_4760_){
_start:
{
lean_object* v___x_4761_; 
v___x_4761_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4758_, v_false_4760_);
return v___x_4761_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_true_elim___redArg(lean_object* v_t_4762_, lean_object* v_true_4763_){
_start:
{
lean_object* v___x_4764_; 
v___x_4764_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4762_, v_true_4763_);
return v___x_4764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_true_elim(lean_object* v_motive_4765_, lean_object* v_t_4766_, lean_object* v_h_4767_, lean_object* v_true_4768_){
_start:
{
lean_object* v___x_4769_; 
v___x_4769_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4766_, v_true_4768_);
return v___x_4769_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_undef_elim___redArg(lean_object* v_t_4770_, lean_object* v_undef_4771_){
_start:
{
lean_object* v___x_4772_; 
v___x_4772_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4770_, v_undef_4771_);
return v___x_4772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_undef_elim(lean_object* v_motive_4773_, lean_object* v_t_4774_, lean_object* v_h_4775_, lean_object* v_undef_4776_){
_start:
{
lean_object* v___x_4777_; 
v___x_4777_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4774_, v_undef_4776_);
return v___x_4777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_bvar_elim___redArg(lean_object* v_t_4778_, lean_object* v_bvar_4779_){
_start:
{
lean_object* v___x_4780_; 
v___x_4780_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4778_, v_bvar_4779_);
return v___x_4780_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_bvar_elim(lean_object* v_motive_4781_, lean_object* v_t_4782_, lean_object* v_h_4783_, lean_object* v_bvar_4784_){
_start:
{
lean_object* v___x_4785_; 
v___x_4785_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_ctorElim___redArg(v_t_4782_, v_bvar_4784_);
return v___x_4785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_toArrowPropResult(uint8_t v_x_4786_){
_start:
{
switch(v_x_4786_)
{
case 0:
{
lean_object* v___x_4787_; 
v___x_4787_ = lean_box(0);
return v___x_4787_;
}
case 1:
{
lean_object* v___x_4788_; 
v___x_4788_ = lean_box(1);
return v___x_4788_;
}
default: 
{
lean_object* v___x_4789_; 
v___x_4789_ = lean_box(2);
return v___x_4789_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_toArrowPropResult___boxed(lean_object* v_x_4790_){
_start:
{
uint8_t v_x_25__boxed_4791_; lean_object* v_res_4792_; 
v_x_25__boxed_4791_ = lean_unbox(v_x_4790_);
v_res_4792_ = l___private_Lean_Meta_InferType_0__Lean_Meta_toArrowPropResult(v_x_25__boxed_4791_);
return v_res_4792_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_toLBool(lean_object* v_x_4793_){
_start:
{
switch(lean_obj_tag(v_x_4793_))
{
case 0:
{
uint8_t v___x_4794_; 
v___x_4794_ = 0;
return v___x_4794_;
}
case 1:
{
uint8_t v___x_4795_; 
v___x_4795_ = 1;
return v___x_4795_;
}
default: 
{
uint8_t v___x_4796_; 
v___x_4796_ = 2;
return v___x_4796_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_toLBool___boxed(lean_object* v_x_4797_){
_start:
{
uint8_t v_res_4798_; lean_object* v_r_4799_; 
v_res_4798_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_toLBool(v_x_4797_);
lean_dec(v_x_4797_);
v_r_4799_ = lean_box(v_res_4798_);
return v_r_4799_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_checkProp(lean_object* v_00_u03c3_4801_, lean_object* v_e_4802_, lean_object* v_numArgs_4803_){
_start:
{
lean_object* v___y_4805_; 
switch(lean_obj_tag(v_e_4802_))
{
case 3:
{
lean_object* v_u_4811_; lean_object* v___x_4812_; uint8_t v___x_4813_; 
v_u_4811_ = lean_ctor_get(v_e_4802_, 0);
lean_inc(v_u_4811_);
lean_dec_ref_known(v_e_4802_, 1);
v___x_4812_ = lean_unsigned_to_nat(0u);
v___x_4813_ = lean_nat_dec_eq(v_numArgs_4803_, v___x_4812_);
lean_dec(v_numArgs_4803_);
if (v___x_4813_ == 0)
{
lean_object* v___x_4814_; 
lean_dec(v_u_4811_);
lean_dec_ref(v_00_u03c3_4801_);
v___x_4814_ = lean_box(2);
return v___x_4814_;
}
else
{
lean_object* v_paramNames_4815_; lean_object* v_lvls_4816_; uint8_t v___x_4817_; 
v_paramNames_4815_ = lean_ctor_get(v_00_u03c3_4801_, 0);
lean_inc(v_paramNames_4815_);
v_lvls_4816_ = lean_ctor_get(v_00_u03c3_4801_, 1);
lean_inc(v_lvls_4816_);
lean_dec_ref(v_00_u03c3_4801_);
v___x_4817_ = l_List_isEmpty___redArg(v_paramNames_4815_);
if (v___x_4817_ == 0)
{
lean_object* v___x_4818_; 
v___x_4818_ = l_Lean_Level_instantiateParams(v_u_4811_, v_paramNames_4815_, v_lvls_4816_);
v___y_4805_ = v___x_4818_;
goto v___jp_4804_;
}
else
{
lean_dec(v_lvls_4816_);
lean_dec(v_paramNames_4815_);
v___y_4805_ = v_u_4811_;
goto v___jp_4804_;
}
}
}
case 7:
{
lean_object* v_body_4819_; lean_object* v_zero_4820_; uint8_t v_isZero_4821_; 
v_body_4819_ = lean_ctor_get(v_e_4802_, 2);
lean_inc_ref(v_body_4819_);
lean_dec_ref_known(v_e_4802_, 3);
v_zero_4820_ = lean_unsigned_to_nat(0u);
v_isZero_4821_ = lean_nat_dec_eq(v_numArgs_4803_, v_zero_4820_);
if (v_isZero_4821_ == 0)
{
lean_object* v_one_4822_; lean_object* v_n_4823_; 
v_one_4822_ = lean_unsigned_to_nat(1u);
v_n_4823_ = lean_nat_sub(v_numArgs_4803_, v_one_4822_);
lean_dec(v_numArgs_4803_);
v_e_4802_ = v_body_4819_;
v_numArgs_4803_ = v_n_4823_;
goto _start;
}
else
{
lean_object* v___x_4825_; 
lean_dec_ref(v_body_4819_);
lean_dec(v_numArgs_4803_);
lean_dec_ref(v_00_u03c3_4801_);
v___x_4825_ = lean_box(2);
return v___x_4825_;
}
}
case 10:
{
lean_object* v_expr_4826_; 
v_expr_4826_ = lean_ctor_get(v_e_4802_, 1);
lean_inc_ref(v_expr_4826_);
lean_dec_ref_known(v_e_4802_, 2);
v_e_4802_ = v_expr_4826_;
goto _start;
}
case 5:
{
lean_object* v_fn_4828_; 
v_fn_4828_ = lean_ctor_get(v_e_4802_, 0);
if (lean_obj_tag(v_fn_4828_) == 4)
{
lean_object* v_declName_4829_; 
v_declName_4829_ = lean_ctor_get(v_fn_4828_, 0);
lean_inc(v_declName_4829_);
if (lean_obj_tag(v_declName_4829_) == 1)
{
lean_object* v_pre_4830_; 
v_pre_4830_ = lean_ctor_get(v_declName_4829_, 0);
if (lean_obj_tag(v_pre_4830_) == 0)
{
lean_object* v_arg_4831_; lean_object* v_str_4832_; lean_object* v___x_4833_; uint8_t v___x_4834_; 
v_arg_4831_ = lean_ctor_get(v_e_4802_, 1);
lean_inc_ref(v_arg_4831_);
lean_dec_ref_known(v_e_4802_, 2);
v_str_4832_ = lean_ctor_get(v_declName_4829_, 1);
lean_inc_ref(v_str_4832_);
lean_dec_ref_known(v_declName_4829_, 2);
v___x_4833_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_checkProp___closed__0));
v___x_4834_ = lean_string_dec_eq(v_str_4832_, v___x_4833_);
lean_dec_ref(v_str_4832_);
if (v___x_4834_ == 0)
{
lean_object* v___x_4835_; 
lean_dec_ref(v_arg_4831_);
lean_dec(v_numArgs_4803_);
lean_dec_ref(v_00_u03c3_4801_);
v___x_4835_ = lean_box(2);
return v___x_4835_;
}
else
{
v_e_4802_ = v_arg_4831_;
goto _start;
}
}
else
{
lean_object* v___x_4837_; 
lean_dec_ref_known(v_declName_4829_, 2);
lean_dec_ref_known(v_e_4802_, 2);
lean_dec(v_numArgs_4803_);
lean_dec_ref(v_00_u03c3_4801_);
v___x_4837_ = lean_box(2);
return v___x_4837_;
}
}
else
{
lean_object* v___x_4838_; 
lean_dec(v_declName_4829_);
lean_dec_ref_known(v_e_4802_, 2);
lean_dec(v_numArgs_4803_);
lean_dec_ref(v_00_u03c3_4801_);
v___x_4838_ = lean_box(2);
return v___x_4838_;
}
}
else
{
lean_object* v___x_4839_; 
lean_dec_ref_known(v_e_4802_, 2);
lean_dec(v_numArgs_4803_);
lean_dec_ref(v_00_u03c3_4801_);
v___x_4839_ = lean_box(2);
return v___x_4839_;
}
}
default: 
{
lean_object* v___x_4840_; 
lean_dec(v_numArgs_4803_);
lean_dec_ref(v_e_4802_);
lean_dec_ref(v_00_u03c3_4801_);
v___x_4840_ = lean_box(2);
return v___x_4840_;
}
}
v___jp_4804_:
{
uint8_t v___x_4806_; 
v___x_4806_ = l_Lean_Level_isNeverZero(v___y_4805_);
if (v___x_4806_ == 0)
{
uint8_t v___x_4807_; 
v___x_4807_ = l_Lean_Level_isZero(v___y_4805_);
lean_dec(v___y_4805_);
if (v___x_4807_ == 0)
{
lean_object* v___x_4808_; 
v___x_4808_ = lean_box(2);
return v___x_4808_;
}
else
{
lean_object* v___x_4809_; 
v___x_4809_ = lean_box(1);
return v___x_4809_;
}
}
else
{
lean_object* v___x_4810_; 
lean_dec(v___y_4805_);
v___x_4810_ = lean_box(0);
return v___x_4810_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_processResult(lean_object* v_00_u03c3_4841_, lean_object* v_r_4842_, lean_object* v_binderType_4843_){
_start:
{
if (lean_obj_tag(v_r_4842_) == 3)
{
lean_object* v_idx_4844_; lean_object* v_numArgs_4845_; lean_object* v___x_4847_; uint8_t v_isShared_4848_; uint8_t v_isSharedCheck_4857_; 
v_idx_4844_ = lean_ctor_get(v_r_4842_, 0);
v_numArgs_4845_ = lean_ctor_get(v_r_4842_, 1);
v_isSharedCheck_4857_ = !lean_is_exclusive(v_r_4842_);
if (v_isSharedCheck_4857_ == 0)
{
v___x_4847_ = v_r_4842_;
v_isShared_4848_ = v_isSharedCheck_4857_;
goto v_resetjp_4846_;
}
else
{
lean_inc(v_numArgs_4845_);
lean_inc(v_idx_4844_);
lean_dec(v_r_4842_);
v___x_4847_ = lean_box(0);
v_isShared_4848_ = v_isSharedCheck_4857_;
goto v_resetjp_4846_;
}
v_resetjp_4846_:
{
lean_object* v_zero_4849_; uint8_t v_isZero_4850_; 
v_zero_4849_ = lean_unsigned_to_nat(0u);
v_isZero_4850_ = lean_nat_dec_eq(v_idx_4844_, v_zero_4849_);
if (v_isZero_4850_ == 1)
{
lean_object* v___x_4851_; 
lean_del_object(v___x_4847_);
lean_dec(v_idx_4844_);
v___x_4851_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_checkProp(v_00_u03c3_4841_, v_binderType_4843_, v_numArgs_4845_);
return v___x_4851_;
}
else
{
lean_object* v_one_4852_; lean_object* v_n_4853_; lean_object* v___x_4855_; 
lean_dec_ref(v_binderType_4843_);
lean_dec_ref(v_00_u03c3_4841_);
v_one_4852_ = lean_unsigned_to_nat(1u);
v_n_4853_ = lean_nat_sub(v_idx_4844_, v_one_4852_);
lean_dec(v_idx_4844_);
if (v_isShared_4848_ == 0)
{
lean_ctor_set(v___x_4847_, 0, v_n_4853_);
v___x_4855_ = v___x_4847_;
goto v_reusejp_4854_;
}
else
{
lean_object* v_reuseFailAlloc_4856_; 
v_reuseFailAlloc_4856_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4856_, 0, v_n_4853_);
lean_ctor_set(v_reuseFailAlloc_4856_, 1, v_numArgs_4845_);
v___x_4855_ = v_reuseFailAlloc_4856_;
goto v_reusejp_4854_;
}
v_reusejp_4854_:
{
return v___x_4855_;
}
}
}
}
else
{
lean_dec_ref(v_binderType_4843_);
lean_dec_ref(v_00_u03c3_4841_);
return v_r_4842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27(lean_object* v_00_u03c3_4858_, lean_object* v_x_4859_, lean_object* v_x_4860_, lean_object* v_a_4861_, lean_object* v_a_4862_, lean_object* v_a_4863_, lean_object* v_a_4864_){
_start:
{
lean_object* v_type_4867_; lean_object* v___y_4868_; lean_object* v___y_4869_; lean_object* v___y_4870_; lean_object* v___y_4871_; 
switch(lean_obj_tag(v_x_4859_))
{
case 7:
{
lean_object* v_binderType_4899_; lean_object* v_body_4900_; lean_object* v_zero_4901_; uint8_t v_isZero_4902_; 
v_binderType_4899_ = lean_ctor_get(v_x_4859_, 1);
v_body_4900_ = lean_ctor_get(v_x_4859_, 2);
v_zero_4901_ = lean_unsigned_to_nat(0u);
v_isZero_4902_ = lean_nat_dec_eq(v_x_4860_, v_zero_4901_);
if (v_isZero_4902_ == 1)
{
v_type_4867_ = v_x_4859_;
v___y_4868_ = v_a_4861_;
v___y_4869_ = v_a_4862_;
v___y_4870_ = v_a_4863_;
v___y_4871_ = v_a_4864_;
goto v___jp_4866_;
}
else
{
lean_object* v_one_4903_; lean_object* v_n_4904_; lean_object* v___x_4905_; 
lean_inc_ref(v_body_4900_);
lean_inc_ref(v_binderType_4899_);
lean_dec_ref_known(v_x_4859_, 3);
v_one_4903_ = lean_unsigned_to_nat(1u);
v_n_4904_ = lean_nat_sub(v_x_4860_, v_one_4903_);
lean_inc_ref(v_00_u03c3_4858_);
v___x_4905_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27(v_00_u03c3_4858_, v_body_4900_, v_n_4904_, v_a_4861_, v_a_4862_, v_a_4863_, v_a_4864_);
lean_dec(v_n_4904_);
if (lean_obj_tag(v___x_4905_) == 0)
{
lean_object* v_a_4906_; lean_object* v___x_4908_; uint8_t v_isShared_4909_; uint8_t v_isSharedCheck_4914_; 
v_a_4906_ = lean_ctor_get(v___x_4905_, 0);
v_isSharedCheck_4914_ = !lean_is_exclusive(v___x_4905_);
if (v_isSharedCheck_4914_ == 0)
{
v___x_4908_ = v___x_4905_;
v_isShared_4909_ = v_isSharedCheck_4914_;
goto v_resetjp_4907_;
}
else
{
lean_inc(v_a_4906_);
lean_dec(v___x_4905_);
v___x_4908_ = lean_box(0);
v_isShared_4909_ = v_isSharedCheck_4914_;
goto v_resetjp_4907_;
}
v_resetjp_4907_:
{
lean_object* v___x_4910_; lean_object* v___x_4912_; 
v___x_4910_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_processResult(v_00_u03c3_4858_, v_a_4906_, v_binderType_4899_);
if (v_isShared_4909_ == 0)
{
lean_ctor_set(v___x_4908_, 0, v___x_4910_);
v___x_4912_ = v___x_4908_;
goto v_reusejp_4911_;
}
else
{
lean_object* v_reuseFailAlloc_4913_; 
v_reuseFailAlloc_4913_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4913_, 0, v___x_4910_);
v___x_4912_ = v_reuseFailAlloc_4913_;
goto v_reusejp_4911_;
}
v_reusejp_4911_:
{
return v___x_4912_;
}
}
}
else
{
lean_dec_ref(v_binderType_4899_);
lean_dec_ref(v_00_u03c3_4858_);
return v___x_4905_;
}
}
}
case 8:
{
lean_object* v_type_4915_; lean_object* v_body_4916_; lean_object* v___x_4917_; 
v_type_4915_ = lean_ctor_get(v_x_4859_, 1);
lean_inc_ref(v_type_4915_);
v_body_4916_ = lean_ctor_get(v_x_4859_, 3);
lean_inc_ref(v_body_4916_);
lean_dec_ref_known(v_x_4859_, 4);
lean_inc_ref(v_00_u03c3_4858_);
v___x_4917_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27(v_00_u03c3_4858_, v_body_4916_, v_x_4860_, v_a_4861_, v_a_4862_, v_a_4863_, v_a_4864_);
if (lean_obj_tag(v___x_4917_) == 0)
{
lean_object* v_a_4918_; lean_object* v___x_4920_; uint8_t v_isShared_4921_; uint8_t v_isSharedCheck_4926_; 
v_a_4918_ = lean_ctor_get(v___x_4917_, 0);
v_isSharedCheck_4926_ = !lean_is_exclusive(v___x_4917_);
if (v_isSharedCheck_4926_ == 0)
{
v___x_4920_ = v___x_4917_;
v_isShared_4921_ = v_isSharedCheck_4926_;
goto v_resetjp_4919_;
}
else
{
lean_inc(v_a_4918_);
lean_dec(v___x_4917_);
v___x_4920_ = lean_box(0);
v_isShared_4921_ = v_isSharedCheck_4926_;
goto v_resetjp_4919_;
}
v_resetjp_4919_:
{
lean_object* v___x_4922_; lean_object* v___x_4924_; 
v___x_4922_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27_processResult(v_00_u03c3_4858_, v_a_4918_, v_type_4915_);
if (v_isShared_4921_ == 0)
{
lean_ctor_set(v___x_4920_, 0, v___x_4922_);
v___x_4924_ = v___x_4920_;
goto v_reusejp_4923_;
}
else
{
lean_object* v_reuseFailAlloc_4925_; 
v_reuseFailAlloc_4925_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4925_, 0, v___x_4922_);
v___x_4924_ = v_reuseFailAlloc_4925_;
goto v_reusejp_4923_;
}
v_reusejp_4923_:
{
return v___x_4924_;
}
}
}
else
{
lean_dec_ref(v_type_4915_);
lean_dec_ref(v_00_u03c3_4858_);
return v___x_4917_;
}
}
case 10:
{
lean_object* v_expr_4927_; 
v_expr_4927_ = lean_ctor_get(v_x_4859_, 1);
lean_inc_ref(v_expr_4927_);
lean_dec_ref_known(v_x_4859_, 2);
v_x_4859_ = v_expr_4927_;
goto _start;
}
case 0:
{
lean_object* v_deBruijnIndex_4929_; lean_object* v___x_4930_; uint8_t v___x_4931_; 
lean_dec_ref(v_00_u03c3_4858_);
v_deBruijnIndex_4929_ = lean_ctor_get(v_x_4859_, 0);
lean_inc(v_deBruijnIndex_4929_);
lean_dec_ref_known(v_x_4859_, 1);
v___x_4930_ = lean_unsigned_to_nat(0u);
v___x_4931_ = lean_nat_dec_eq(v_x_4860_, v___x_4930_);
if (v___x_4931_ == 0)
{
lean_dec(v_deBruijnIndex_4929_);
goto v___jp_4896_;
}
else
{
lean_object* v___x_4932_; lean_object* v___x_4933_; 
v___x_4932_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_4932_, 0, v_deBruijnIndex_4929_);
lean_ctor_set(v___x_4932_, 1, v___x_4930_);
v___x_4933_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4933_, 0, v___x_4932_);
return v___x_4933_;
}
}
default: 
{
lean_object* v___x_4934_; uint8_t v___x_4935_; 
v___x_4934_ = lean_unsigned_to_nat(0u);
v___x_4935_ = lean_nat_dec_eq(v_x_4860_, v___x_4934_);
if (v___x_4935_ == 0)
{
lean_dec_ref(v_x_4859_);
lean_dec_ref(v_00_u03c3_4858_);
goto v___jp_4896_;
}
else
{
v_type_4867_ = v_x_4859_;
v___y_4868_ = v_a_4861_;
v___y_4869_ = v_a_4862_;
v___y_4870_ = v_a_4863_;
v___y_4871_ = v_a_4864_;
goto v___jp_4866_;
}
}
}
v___jp_4866_:
{
lean_object* v___x_4872_; 
v___x_4872_ = l_Lean_Expr_getAppFn(v_type_4867_);
if (lean_obj_tag(v___x_4872_) == 0)
{
lean_object* v_deBruijnIndex_4873_; lean_object* v___x_4874_; lean_object* v___x_4875_; lean_object* v___x_4876_; 
lean_dec_ref(v_00_u03c3_4858_);
v_deBruijnIndex_4873_ = lean_ctor_get(v___x_4872_, 0);
lean_inc(v_deBruijnIndex_4873_);
lean_dec_ref_known(v___x_4872_, 1);
v___x_4874_ = l_Lean_Expr_getAppNumArgs(v_type_4867_);
lean_dec_ref(v_type_4867_);
v___x_4875_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_4875_, 0, v_deBruijnIndex_4873_);
lean_ctor_set(v___x_4875_, 1, v___x_4874_);
v___x_4876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4876_, 0, v___x_4875_);
return v___x_4876_;
}
else
{
lean_object* v___x_4877_; 
lean_dec_ref(v___x_4872_);
v___x_4877_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickCore(v_00_u03c3_4858_, v_type_4867_, v___y_4868_, v___y_4869_, v___y_4870_, v___y_4871_);
if (lean_obj_tag(v___x_4877_) == 0)
{
lean_object* v_a_4878_; lean_object* v___x_4880_; uint8_t v_isShared_4881_; uint8_t v_isSharedCheck_4887_; 
v_a_4878_ = lean_ctor_get(v___x_4877_, 0);
v_isSharedCheck_4887_ = !lean_is_exclusive(v___x_4877_);
if (v_isSharedCheck_4887_ == 0)
{
v___x_4880_ = v___x_4877_;
v_isShared_4881_ = v_isSharedCheck_4887_;
goto v_resetjp_4879_;
}
else
{
lean_inc(v_a_4878_);
lean_dec(v___x_4877_);
v___x_4880_ = lean_box(0);
v_isShared_4881_ = v_isSharedCheck_4887_;
goto v_resetjp_4879_;
}
v_resetjp_4879_:
{
uint8_t v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4885_; 
v___x_4882_ = lean_unbox(v_a_4878_);
lean_dec(v_a_4878_);
v___x_4883_ = l___private_Lean_Meta_InferType_0__Lean_Meta_toArrowPropResult(v___x_4882_);
if (v_isShared_4881_ == 0)
{
lean_ctor_set(v___x_4880_, 0, v___x_4883_);
v___x_4885_ = v___x_4880_;
goto v_reusejp_4884_;
}
else
{
lean_object* v_reuseFailAlloc_4886_; 
v_reuseFailAlloc_4886_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4886_, 0, v___x_4883_);
v___x_4885_ = v_reuseFailAlloc_4886_;
goto v_reusejp_4884_;
}
v_reusejp_4884_:
{
return v___x_4885_;
}
}
}
else
{
lean_object* v_a_4888_; lean_object* v___x_4890_; uint8_t v_isShared_4891_; uint8_t v_isSharedCheck_4895_; 
v_a_4888_ = lean_ctor_get(v___x_4877_, 0);
v_isSharedCheck_4895_ = !lean_is_exclusive(v___x_4877_);
if (v_isSharedCheck_4895_ == 0)
{
v___x_4890_ = v___x_4877_;
v_isShared_4891_ = v_isSharedCheck_4895_;
goto v_resetjp_4889_;
}
else
{
lean_inc(v_a_4888_);
lean_dec(v___x_4877_);
v___x_4890_ = lean_box(0);
v_isShared_4891_ = v_isSharedCheck_4895_;
goto v_resetjp_4889_;
}
v_resetjp_4889_:
{
lean_object* v___x_4893_; 
if (v_isShared_4891_ == 0)
{
v___x_4893_ = v___x_4890_;
goto v_reusejp_4892_;
}
else
{
lean_object* v_reuseFailAlloc_4894_; 
v_reuseFailAlloc_4894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4894_, 0, v_a_4888_);
v___x_4893_ = v_reuseFailAlloc_4894_;
goto v_reusejp_4892_;
}
v_reusejp_4892_:
{
return v___x_4893_;
}
}
}
}
}
v___jp_4896_:
{
lean_object* v___x_4897_; lean_object* v___x_4898_; 
v___x_4897_ = lean_box(2);
v___x_4898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4898_, 0, v___x_4897_);
return v___x_4898_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27___boxed(lean_object* v_00_u03c3_4936_, lean_object* v_x_4937_, lean_object* v_x_4938_, lean_object* v_a_4939_, lean_object* v_a_4940_, lean_object* v_a_4941_, lean_object* v_a_4942_, lean_object* v_a_4943_){
_start:
{
lean_object* v_res_4944_; 
v_res_4944_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27(v_00_u03c3_4936_, v_x_4937_, v_x_4938_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_);
lean_dec(v_a_4942_);
lean_dec_ref(v_a_4941_);
lean_dec(v_a_4940_);
lean_dec_ref(v_a_4939_);
lean_dec(v_x_4938_);
return v_res_4944_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(lean_object* v_00_u03c3_4945_, lean_object* v_e_4946_, lean_object* v_n_4947_, lean_object* v_a_4948_, lean_object* v_a_4949_, lean_object* v_a_4950_, lean_object* v_a_4951_){
_start:
{
lean_object* v___x_4953_; 
v___x_4953_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition_x27(v_00_u03c3_4945_, v_e_4946_, v_n_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_);
if (lean_obj_tag(v___x_4953_) == 0)
{
lean_object* v_a_4954_; lean_object* v___x_4956_; uint8_t v_isShared_4957_; uint8_t v_isSharedCheck_4963_; 
v_a_4954_ = lean_ctor_get(v___x_4953_, 0);
v_isSharedCheck_4963_ = !lean_is_exclusive(v___x_4953_);
if (v_isSharedCheck_4963_ == 0)
{
v___x_4956_ = v___x_4953_;
v_isShared_4957_ = v_isSharedCheck_4963_;
goto v_resetjp_4955_;
}
else
{
lean_inc(v_a_4954_);
lean_dec(v___x_4953_);
v___x_4956_ = lean_box(0);
v_isShared_4957_ = v_isSharedCheck_4963_;
goto v_resetjp_4955_;
}
v_resetjp_4955_:
{
uint8_t v___x_4958_; lean_object* v___x_4959_; lean_object* v___x_4961_; 
v___x_4958_ = l___private_Lean_Meta_InferType_0__Lean_Meta_ArrowPropResult_toLBool(v_a_4954_);
lean_dec(v_a_4954_);
v___x_4959_ = lean_box(v___x_4958_);
if (v_isShared_4957_ == 0)
{
lean_ctor_set(v___x_4956_, 0, v___x_4959_);
v___x_4961_ = v___x_4956_;
goto v_reusejp_4960_;
}
else
{
lean_object* v_reuseFailAlloc_4962_; 
v_reuseFailAlloc_4962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4962_, 0, v___x_4959_);
v___x_4961_ = v_reuseFailAlloc_4962_;
goto v_reusejp_4960_;
}
v_reusejp_4960_:
{
return v___x_4961_;
}
}
}
else
{
lean_object* v_a_4964_; lean_object* v___x_4966_; uint8_t v_isShared_4967_; uint8_t v_isSharedCheck_4971_; 
v_a_4964_ = lean_ctor_get(v___x_4953_, 0);
v_isSharedCheck_4971_ = !lean_is_exclusive(v___x_4953_);
if (v_isSharedCheck_4971_ == 0)
{
v___x_4966_ = v___x_4953_;
v_isShared_4967_ = v_isSharedCheck_4971_;
goto v_resetjp_4965_;
}
else
{
lean_inc(v_a_4964_);
lean_dec(v___x_4953_);
v___x_4966_ = lean_box(0);
v_isShared_4967_ = v_isSharedCheck_4971_;
goto v_resetjp_4965_;
}
v_resetjp_4965_:
{
lean_object* v___x_4969_; 
if (v_isShared_4967_ == 0)
{
v___x_4969_ = v___x_4966_;
goto v_reusejp_4968_;
}
else
{
lean_object* v_reuseFailAlloc_4970_; 
v_reuseFailAlloc_4970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4970_, 0, v_a_4964_);
v___x_4969_ = v_reuseFailAlloc_4970_;
goto v_reusejp_4968_;
}
v_reusejp_4968_:
{
return v___x_4969_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition___boxed(lean_object* v_00_u03c3_4972_, lean_object* v_e_4973_, lean_object* v_n_4974_, lean_object* v_a_4975_, lean_object* v_a_4976_, lean_object* v_a_4977_, lean_object* v_a_4978_, lean_object* v_a_4979_){
_start:
{
lean_object* v_res_4980_; 
v_res_4980_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(v_00_u03c3_4972_, v_e_4973_, v_n_4974_, v_a_4975_, v_a_4976_, v_a_4977_, v_a_4978_);
lean_dec(v_a_4978_);
lean_dec_ref(v_a_4977_);
lean_dec(v_a_4976_);
lean_dec_ref(v_a_4975_);
lean_dec(v_n_4974_);
return v_res_4980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isProofQuick(lean_object* v_x_4981_, lean_object* v_a_4982_, lean_object* v_a_4983_, lean_object* v_a_4984_, lean_object* v_a_4985_){
_start:
{
switch(lean_obj_tag(v_x_4981_))
{
case 1:
{
lean_object* v_fvarId_4987_; lean_object* v___x_4988_; 
v_fvarId_4987_ = lean_ctor_get(v_x_4981_, 0);
lean_inc(v_fvarId_4987_);
lean_dec_ref_known(v_x_4981_, 1);
v___x_4988_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_4987_, v_a_4982_, v_a_4984_, v_a_4985_);
if (lean_obj_tag(v___x_4988_) == 0)
{
lean_object* v_a_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; 
v_a_4989_ = lean_ctor_get(v___x_4988_, 0);
lean_inc(v_a_4989_);
lean_dec_ref_known(v___x_4988_, 1);
v___x_4990_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_4991_ = lean_unsigned_to_nat(0u);
v___x_4992_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(v___x_4990_, v_a_4989_, v___x_4991_, v_a_4982_, v_a_4983_, v_a_4984_, v_a_4985_);
return v___x_4992_;
}
else
{
lean_object* v_a_4993_; lean_object* v___x_4995_; uint8_t v_isShared_4996_; uint8_t v_isSharedCheck_5000_; 
v_a_4993_ = lean_ctor_get(v___x_4988_, 0);
v_isSharedCheck_5000_ = !lean_is_exclusive(v___x_4988_);
if (v_isSharedCheck_5000_ == 0)
{
v___x_4995_ = v___x_4988_;
v_isShared_4996_ = v_isSharedCheck_5000_;
goto v_resetjp_4994_;
}
else
{
lean_inc(v_a_4993_);
lean_dec(v___x_4988_);
v___x_4995_ = lean_box(0);
v_isShared_4996_ = v_isSharedCheck_5000_;
goto v_resetjp_4994_;
}
v_resetjp_4994_:
{
lean_object* v___x_4998_; 
if (v_isShared_4996_ == 0)
{
v___x_4998_ = v___x_4995_;
goto v_reusejp_4997_;
}
else
{
lean_object* v_reuseFailAlloc_4999_; 
v_reuseFailAlloc_4999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4999_, 0, v_a_4993_);
v___x_4998_ = v_reuseFailAlloc_4999_;
goto v_reusejp_4997_;
}
v_reusejp_4997_:
{
return v___x_4998_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_5001_; lean_object* v___x_5002_; 
v_mvarId_5001_ = lean_ctor_get(v_x_4981_, 0);
lean_inc(v_mvarId_5001_);
lean_dec_ref_known(v_x_4981_, 1);
v___x_5002_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(v_mvarId_5001_, v_a_4982_, v_a_4983_, v_a_4984_, v_a_4985_);
if (lean_obj_tag(v___x_5002_) == 0)
{
lean_object* v_a_5003_; lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; 
v_a_5003_ = lean_ctor_get(v___x_5002_, 0);
lean_inc(v_a_5003_);
lean_dec_ref_known(v___x_5002_, 1);
v___x_5004_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_5005_ = lean_unsigned_to_nat(0u);
v___x_5006_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(v___x_5004_, v_a_5003_, v___x_5005_, v_a_4982_, v_a_4983_, v_a_4984_, v_a_4985_);
return v___x_5006_;
}
else
{
lean_object* v_a_5007_; lean_object* v___x_5009_; uint8_t v_isShared_5010_; uint8_t v_isSharedCheck_5014_; 
v_a_5007_ = lean_ctor_get(v___x_5002_, 0);
v_isSharedCheck_5014_ = !lean_is_exclusive(v___x_5002_);
if (v_isSharedCheck_5014_ == 0)
{
v___x_5009_ = v___x_5002_;
v_isShared_5010_ = v_isSharedCheck_5014_;
goto v_resetjp_5008_;
}
else
{
lean_inc(v_a_5007_);
lean_dec(v___x_5002_);
v___x_5009_ = lean_box(0);
v_isShared_5010_ = v_isSharedCheck_5014_;
goto v_resetjp_5008_;
}
v_resetjp_5008_:
{
lean_object* v___x_5012_; 
if (v_isShared_5010_ == 0)
{
v___x_5012_ = v___x_5009_;
goto v_reusejp_5011_;
}
else
{
lean_object* v_reuseFailAlloc_5013_; 
v_reuseFailAlloc_5013_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5013_, 0, v_a_5007_);
v___x_5012_ = v_reuseFailAlloc_5013_;
goto v_reusejp_5011_;
}
v_reusejp_5011_:
{
return v___x_5012_;
}
}
}
}
case 3:
{
uint8_t v___x_5015_; lean_object* v___x_5016_; lean_object* v___x_5017_; 
lean_dec_ref_known(v_x_4981_, 1);
v___x_5015_ = 0;
v___x_5016_ = lean_box(v___x_5015_);
v___x_5017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5017_, 0, v___x_5016_);
return v___x_5017_;
}
case 4:
{
lean_object* v_declName_5018_; lean_object* v_us_5019_; lean_object* v___x_5020_; 
v_declName_5018_ = lean_ctor_get(v_x_4981_, 0);
lean_inc(v_declName_5018_);
v_us_5019_ = lean_ctor_get(v_x_4981_, 1);
lean_inc(v_us_5019_);
lean_dec_ref_known(v_x_4981_, 2);
v___x_5020_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(v_declName_5018_, v_us_5019_, v_a_4982_, v_a_4983_, v_a_4984_, v_a_4985_);
if (lean_obj_tag(v___x_5020_) == 0)
{
lean_object* v_a_5021_; lean_object* v_fst_5022_; lean_object* v_snd_5023_; lean_object* v___x_5024_; lean_object* v___x_5025_; 
v_a_5021_ = lean_ctor_get(v___x_5020_, 0);
lean_inc(v_a_5021_);
lean_dec_ref_known(v___x_5020_, 1);
v_fst_5022_ = lean_ctor_get(v_a_5021_, 0);
lean_inc(v_fst_5022_);
v_snd_5023_ = lean_ctor_get(v_a_5021_, 1);
lean_inc(v_snd_5023_);
lean_dec(v_a_5021_);
v___x_5024_ = lean_unsigned_to_nat(0u);
v___x_5025_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(v_snd_5023_, v_fst_5022_, v___x_5024_, v_a_4982_, v_a_4983_, v_a_4984_, v_a_4985_);
return v___x_5025_;
}
else
{
lean_object* v_a_5026_; lean_object* v___x_5028_; uint8_t v_isShared_5029_; uint8_t v_isSharedCheck_5033_; 
v_a_5026_ = lean_ctor_get(v___x_5020_, 0);
v_isSharedCheck_5033_ = !lean_is_exclusive(v___x_5020_);
if (v_isSharedCheck_5033_ == 0)
{
v___x_5028_ = v___x_5020_;
v_isShared_5029_ = v_isSharedCheck_5033_;
goto v_resetjp_5027_;
}
else
{
lean_inc(v_a_5026_);
lean_dec(v___x_5020_);
v___x_5028_ = lean_box(0);
v_isShared_5029_ = v_isSharedCheck_5033_;
goto v_resetjp_5027_;
}
v_resetjp_5027_:
{
lean_object* v___x_5031_; 
if (v_isShared_5029_ == 0)
{
v___x_5031_ = v___x_5028_;
goto v_reusejp_5030_;
}
else
{
lean_object* v_reuseFailAlloc_5032_; 
v_reuseFailAlloc_5032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5032_, 0, v_a_5026_);
v___x_5031_ = v_reuseFailAlloc_5032_;
goto v_reusejp_5030_;
}
v_reusejp_5030_:
{
return v___x_5031_;
}
}
}
}
case 5:
{
lean_object* v_fn_5034_; lean_object* v___x_5035_; lean_object* v___x_5036_; 
v_fn_5034_ = lean_ctor_get(v_x_4981_, 0);
lean_inc_ref(v_fn_5034_);
lean_dec_ref_known(v_x_4981_, 2);
v___x_5035_ = lean_unsigned_to_nat(1u);
v___x_5036_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isProofQuickApp(v_fn_5034_, v___x_5035_, v_a_4982_, v_a_4983_, v_a_4984_, v_a_4985_);
return v___x_5036_;
}
case 6:
{
lean_object* v_body_5037_; 
v_body_5037_ = lean_ctor_get(v_x_4981_, 2);
lean_inc_ref(v_body_5037_);
lean_dec_ref_known(v_x_4981_, 3);
v_x_4981_ = v_body_5037_;
goto _start;
}
case 7:
{
uint8_t v___x_5039_; lean_object* v___x_5040_; lean_object* v___x_5041_; 
lean_dec_ref_known(v_x_4981_, 3);
v___x_5039_ = 0;
v___x_5040_ = lean_box(v___x_5039_);
v___x_5041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5041_, 0, v___x_5040_);
return v___x_5041_;
}
case 8:
{
lean_object* v_body_5042_; 
v_body_5042_ = lean_ctor_get(v_x_4981_, 3);
lean_inc_ref(v_body_5042_);
lean_dec_ref_known(v_x_4981_, 4);
v_x_4981_ = v_body_5042_;
goto _start;
}
case 9:
{
uint8_t v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; 
lean_dec_ref_known(v_x_4981_, 1);
v___x_5044_ = 0;
v___x_5045_ = lean_box(v___x_5044_);
v___x_5046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5046_, 0, v___x_5045_);
return v___x_5046_;
}
case 10:
{
lean_object* v_expr_5047_; 
v_expr_5047_ = lean_ctor_get(v_x_4981_, 1);
lean_inc_ref(v_expr_5047_);
lean_dec_ref_known(v_x_4981_, 2);
v_x_4981_ = v_expr_5047_;
goto _start;
}
default: 
{
uint8_t v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; 
lean_dec_ref(v_x_4981_);
v___x_5049_ = 2;
v___x_5050_ = lean_box(v___x_5049_);
v___x_5051_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5051_, 0, v___x_5050_);
return v___x_5051_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isProofQuickApp(lean_object* v_x_5052_, lean_object* v_x_5053_, lean_object* v_a_5054_, lean_object* v_a_5055_, lean_object* v_a_5056_, lean_object* v_a_5057_){
_start:
{
switch(lean_obj_tag(v_x_5052_))
{
case 4:
{
lean_object* v_declName_5059_; lean_object* v_us_5060_; lean_object* v___x_5061_; 
v_declName_5059_ = lean_ctor_get(v_x_5052_, 0);
lean_inc(v_declName_5059_);
v_us_5060_ = lean_ctor_get(v_x_5052_, 1);
lean_inc(v_us_5060_);
lean_dec_ref_known(v_x_5052_, 2);
v___x_5061_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(v_declName_5059_, v_us_5060_, v_a_5054_, v_a_5055_, v_a_5056_, v_a_5057_);
if (lean_obj_tag(v___x_5061_) == 0)
{
lean_object* v_a_5062_; lean_object* v_fst_5063_; lean_object* v_snd_5064_; lean_object* v___x_5065_; 
v_a_5062_ = lean_ctor_get(v___x_5061_, 0);
lean_inc(v_a_5062_);
lean_dec_ref_known(v___x_5061_, 1);
v_fst_5063_ = lean_ctor_get(v_a_5062_, 0);
lean_inc(v_fst_5063_);
v_snd_5064_ = lean_ctor_get(v_a_5062_, 1);
lean_inc(v_snd_5064_);
lean_dec(v_a_5062_);
v___x_5065_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(v_snd_5064_, v_fst_5063_, v_x_5053_, v_a_5054_, v_a_5055_, v_a_5056_, v_a_5057_);
lean_dec(v_x_5053_);
return v___x_5065_;
}
else
{
lean_object* v_a_5066_; lean_object* v___x_5068_; uint8_t v_isShared_5069_; uint8_t v_isSharedCheck_5073_; 
lean_dec(v_x_5053_);
v_a_5066_ = lean_ctor_get(v___x_5061_, 0);
v_isSharedCheck_5073_ = !lean_is_exclusive(v___x_5061_);
if (v_isSharedCheck_5073_ == 0)
{
v___x_5068_ = v___x_5061_;
v_isShared_5069_ = v_isSharedCheck_5073_;
goto v_resetjp_5067_;
}
else
{
lean_inc(v_a_5066_);
lean_dec(v___x_5061_);
v___x_5068_ = lean_box(0);
v_isShared_5069_ = v_isSharedCheck_5073_;
goto v_resetjp_5067_;
}
v_resetjp_5067_:
{
lean_object* v___x_5071_; 
if (v_isShared_5069_ == 0)
{
v___x_5071_ = v___x_5068_;
goto v_reusejp_5070_;
}
else
{
lean_object* v_reuseFailAlloc_5072_; 
v_reuseFailAlloc_5072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5072_, 0, v_a_5066_);
v___x_5071_ = v_reuseFailAlloc_5072_;
goto v_reusejp_5070_;
}
v_reusejp_5070_:
{
return v___x_5071_;
}
}
}
}
case 1:
{
lean_object* v_fvarId_5074_; lean_object* v___x_5075_; 
v_fvarId_5074_ = lean_ctor_get(v_x_5052_, 0);
lean_inc(v_fvarId_5074_);
lean_dec_ref_known(v_x_5052_, 1);
v___x_5075_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_5074_, v_a_5054_, v_a_5056_, v_a_5057_);
if (lean_obj_tag(v___x_5075_) == 0)
{
lean_object* v_a_5076_; lean_object* v___x_5077_; lean_object* v___x_5078_; 
v_a_5076_ = lean_ctor_get(v___x_5075_, 0);
lean_inc(v_a_5076_);
lean_dec_ref_known(v___x_5075_, 1);
v___x_5077_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_5078_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(v___x_5077_, v_a_5076_, v_x_5053_, v_a_5054_, v_a_5055_, v_a_5056_, v_a_5057_);
lean_dec(v_x_5053_);
return v___x_5078_;
}
else
{
lean_object* v_a_5079_; lean_object* v___x_5081_; uint8_t v_isShared_5082_; uint8_t v_isSharedCheck_5086_; 
lean_dec(v_x_5053_);
v_a_5079_ = lean_ctor_get(v___x_5075_, 0);
v_isSharedCheck_5086_ = !lean_is_exclusive(v___x_5075_);
if (v_isSharedCheck_5086_ == 0)
{
v___x_5081_ = v___x_5075_;
v_isShared_5082_ = v_isSharedCheck_5086_;
goto v_resetjp_5080_;
}
else
{
lean_inc(v_a_5079_);
lean_dec(v___x_5075_);
v___x_5081_ = lean_box(0);
v_isShared_5082_ = v_isSharedCheck_5086_;
goto v_resetjp_5080_;
}
v_resetjp_5080_:
{
lean_object* v___x_5084_; 
if (v_isShared_5082_ == 0)
{
v___x_5084_ = v___x_5081_;
goto v_reusejp_5083_;
}
else
{
lean_object* v_reuseFailAlloc_5085_; 
v_reuseFailAlloc_5085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5085_, 0, v_a_5079_);
v___x_5084_ = v_reuseFailAlloc_5085_;
goto v_reusejp_5083_;
}
v_reusejp_5083_:
{
return v___x_5084_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_5087_; lean_object* v___x_5088_; 
v_mvarId_5087_ = lean_ctor_get(v_x_5052_, 0);
lean_inc(v_mvarId_5087_);
lean_dec_ref_known(v_x_5052_, 1);
v___x_5088_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(v_mvarId_5087_, v_a_5054_, v_a_5055_, v_a_5056_, v_a_5057_);
if (lean_obj_tag(v___x_5088_) == 0)
{
lean_object* v_a_5089_; lean_object* v___x_5090_; lean_object* v___x_5091_; 
v_a_5089_ = lean_ctor_get(v___x_5088_, 0);
lean_inc(v_a_5089_);
lean_dec_ref_known(v___x_5088_, 1);
v___x_5090_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_isPropQuickApp___closed__0));
v___x_5091_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowProposition(v___x_5090_, v_a_5089_, v_x_5053_, v_a_5054_, v_a_5055_, v_a_5056_, v_a_5057_);
lean_dec(v_x_5053_);
return v___x_5091_;
}
else
{
lean_object* v_a_5092_; lean_object* v___x_5094_; uint8_t v_isShared_5095_; uint8_t v_isSharedCheck_5099_; 
lean_dec(v_x_5053_);
v_a_5092_ = lean_ctor_get(v___x_5088_, 0);
v_isSharedCheck_5099_ = !lean_is_exclusive(v___x_5088_);
if (v_isSharedCheck_5099_ == 0)
{
v___x_5094_ = v___x_5088_;
v_isShared_5095_ = v_isSharedCheck_5099_;
goto v_resetjp_5093_;
}
else
{
lean_inc(v_a_5092_);
lean_dec(v___x_5088_);
v___x_5094_ = lean_box(0);
v_isShared_5095_ = v_isSharedCheck_5099_;
goto v_resetjp_5093_;
}
v_resetjp_5093_:
{
lean_object* v___x_5097_; 
if (v_isShared_5095_ == 0)
{
v___x_5097_ = v___x_5094_;
goto v_reusejp_5096_;
}
else
{
lean_object* v_reuseFailAlloc_5098_; 
v_reuseFailAlloc_5098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5098_, 0, v_a_5092_);
v___x_5097_ = v_reuseFailAlloc_5098_;
goto v_reusejp_5096_;
}
v_reusejp_5096_:
{
return v___x_5097_;
}
}
}
}
case 5:
{
lean_object* v_fn_5100_; lean_object* v___x_5101_; lean_object* v___x_5102_; 
v_fn_5100_ = lean_ctor_get(v_x_5052_, 0);
lean_inc_ref(v_fn_5100_);
lean_dec_ref_known(v_x_5052_, 2);
v___x_5101_ = lean_unsigned_to_nat(1u);
v___x_5102_ = lean_nat_add(v_x_5053_, v___x_5101_);
lean_dec(v_x_5053_);
v_x_5052_ = v_fn_5100_;
v_x_5053_ = v___x_5102_;
goto _start;
}
case 10:
{
lean_object* v_expr_5104_; 
v_expr_5104_ = lean_ctor_get(v_x_5052_, 1);
lean_inc_ref(v_expr_5104_);
lean_dec_ref_known(v_x_5052_, 2);
v_x_5052_ = v_expr_5104_;
goto _start;
}
case 8:
{
lean_object* v_body_5106_; 
v_body_5106_ = lean_ctor_get(v_x_5052_, 3);
lean_inc_ref(v_body_5106_);
lean_dec_ref_known(v_x_5052_, 4);
v_x_5052_ = v_body_5106_;
goto _start;
}
case 6:
{
lean_object* v_body_5108_; lean_object* v_zero_5109_; uint8_t v_isZero_5110_; 
v_body_5108_ = lean_ctor_get(v_x_5052_, 2);
lean_inc_ref(v_body_5108_);
lean_dec_ref_known(v_x_5052_, 3);
v_zero_5109_ = lean_unsigned_to_nat(0u);
v_isZero_5110_ = lean_nat_dec_eq(v_x_5053_, v_zero_5109_);
if (v_isZero_5110_ == 1)
{
lean_object* v___x_5111_; 
lean_dec(v_x_5053_);
v___x_5111_ = l_Lean_Meta_isProofQuick(v_body_5108_, v_a_5054_, v_a_5055_, v_a_5056_, v_a_5057_);
return v___x_5111_;
}
else
{
lean_object* v_one_5112_; lean_object* v_n_5113_; 
v_one_5112_ = lean_unsigned_to_nat(1u);
v_n_5113_ = lean_nat_sub(v_x_5053_, v_one_5112_);
lean_dec(v_x_5053_);
v_x_5052_ = v_body_5108_;
v_x_5053_ = v_n_5113_;
goto _start;
}
}
default: 
{
uint8_t v___x_5115_; lean_object* v___x_5116_; lean_object* v___x_5117_; 
lean_dec(v_x_5053_);
lean_dec_ref(v_x_5052_);
v___x_5115_ = 2;
v___x_5116_ = lean_box(v___x_5115_);
v___x_5117_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5117_, 0, v___x_5116_);
return v___x_5117_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isProofQuickApp___boxed(lean_object* v_x_5118_, lean_object* v_x_5119_, lean_object* v_a_5120_, lean_object* v_a_5121_, lean_object* v_a_5122_, lean_object* v_a_5123_, lean_object* v_a_5124_){
_start:
{
lean_object* v_res_5125_; 
v_res_5125_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isProofQuickApp(v_x_5118_, v_x_5119_, v_a_5120_, v_a_5121_, v_a_5122_, v_a_5123_);
lean_dec(v_a_5123_);
lean_dec_ref(v_a_5122_);
lean_dec(v_a_5121_);
lean_dec_ref(v_a_5120_);
return v_res_5125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isProofQuick___boxed(lean_object* v_x_5126_, lean_object* v_a_5127_, lean_object* v_a_5128_, lean_object* v_a_5129_, lean_object* v_a_5130_, lean_object* v_a_5131_){
_start:
{
lean_object* v_res_5132_; 
v_res_5132_ = l_Lean_Meta_isProofQuick(v_x_5126_, v_a_5127_, v_a_5128_, v_a_5129_, v_a_5130_);
lean_dec(v_a_5130_);
lean_dec_ref(v_a_5129_);
lean_dec(v_a_5128_);
lean_dec_ref(v_a_5127_);
return v_res_5132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isProof(lean_object* v_e_5133_, lean_object* v_a_5134_, lean_object* v_a_5135_, lean_object* v_a_5136_, lean_object* v_a_5137_){
_start:
{
lean_object* v___x_5139_; 
lean_inc_ref(v_e_5133_);
v___x_5139_ = l_Lean_Meta_isProofQuick(v_e_5133_, v_a_5134_, v_a_5135_, v_a_5136_, v_a_5137_);
if (lean_obj_tag(v___x_5139_) == 0)
{
lean_object* v_a_5140_; lean_object* v___x_5142_; uint8_t v_isShared_5143_; uint8_t v_isSharedCheck_5166_; 
v_a_5140_ = lean_ctor_get(v___x_5139_, 0);
v_isSharedCheck_5166_ = !lean_is_exclusive(v___x_5139_);
if (v_isSharedCheck_5166_ == 0)
{
v___x_5142_ = v___x_5139_;
v_isShared_5143_ = v_isSharedCheck_5166_;
goto v_resetjp_5141_;
}
else
{
lean_inc(v_a_5140_);
lean_dec(v___x_5139_);
v___x_5142_ = lean_box(0);
v_isShared_5143_ = v_isSharedCheck_5166_;
goto v_resetjp_5141_;
}
v_resetjp_5141_:
{
uint8_t v___x_5144_; 
v___x_5144_ = lean_unbox(v_a_5140_);
lean_dec(v_a_5140_);
switch(v___x_5144_)
{
case 0:
{
uint8_t v___x_5145_; lean_object* v___x_5146_; lean_object* v___x_5148_; 
lean_dec_ref(v_e_5133_);
v___x_5145_ = 0;
v___x_5146_ = lean_box(v___x_5145_);
if (v_isShared_5143_ == 0)
{
lean_ctor_set(v___x_5142_, 0, v___x_5146_);
v___x_5148_ = v___x_5142_;
goto v_reusejp_5147_;
}
else
{
lean_object* v_reuseFailAlloc_5149_; 
v_reuseFailAlloc_5149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5149_, 0, v___x_5146_);
v___x_5148_ = v_reuseFailAlloc_5149_;
goto v_reusejp_5147_;
}
v_reusejp_5147_:
{
return v___x_5148_;
}
}
case 1:
{
uint8_t v___x_5150_; lean_object* v___x_5151_; lean_object* v___x_5153_; 
lean_dec_ref(v_e_5133_);
v___x_5150_ = 1;
v___x_5151_ = lean_box(v___x_5150_);
if (v_isShared_5143_ == 0)
{
lean_ctor_set(v___x_5142_, 0, v___x_5151_);
v___x_5153_ = v___x_5142_;
goto v_reusejp_5152_;
}
else
{
lean_object* v_reuseFailAlloc_5154_; 
v_reuseFailAlloc_5154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5154_, 0, v___x_5151_);
v___x_5153_ = v_reuseFailAlloc_5154_;
goto v_reusejp_5152_;
}
v_reusejp_5152_:
{
return v___x_5153_;
}
}
default: 
{
lean_object* v___x_5155_; 
lean_del_object(v___x_5142_);
v___x_5155_ = lean_infer_type(v_e_5133_, v_a_5134_, v_a_5135_, v_a_5136_, v_a_5137_);
if (lean_obj_tag(v___x_5155_) == 0)
{
lean_object* v_a_5156_; lean_object* v___x_5157_; 
v_a_5156_ = lean_ctor_get(v___x_5155_, 0);
lean_inc(v_a_5156_);
lean_dec_ref_known(v___x_5155_, 1);
v___x_5157_ = l_Lean_Meta_isProp(v_a_5156_, v_a_5134_, v_a_5135_, v_a_5136_, v_a_5137_);
return v___x_5157_;
}
else
{
lean_object* v_a_5158_; lean_object* v___x_5160_; uint8_t v_isShared_5161_; uint8_t v_isSharedCheck_5165_; 
v_a_5158_ = lean_ctor_get(v___x_5155_, 0);
v_isSharedCheck_5165_ = !lean_is_exclusive(v___x_5155_);
if (v_isSharedCheck_5165_ == 0)
{
v___x_5160_ = v___x_5155_;
v_isShared_5161_ = v_isSharedCheck_5165_;
goto v_resetjp_5159_;
}
else
{
lean_inc(v_a_5158_);
lean_dec(v___x_5155_);
v___x_5160_ = lean_box(0);
v_isShared_5161_ = v_isSharedCheck_5165_;
goto v_resetjp_5159_;
}
v_resetjp_5159_:
{
lean_object* v___x_5163_; 
if (v_isShared_5161_ == 0)
{
v___x_5163_ = v___x_5160_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5164_; 
v_reuseFailAlloc_5164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5164_, 0, v_a_5158_);
v___x_5163_ = v_reuseFailAlloc_5164_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
return v___x_5163_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5167_; lean_object* v___x_5169_; uint8_t v_isShared_5170_; uint8_t v_isSharedCheck_5174_; 
lean_dec_ref(v_e_5133_);
v_a_5167_ = lean_ctor_get(v___x_5139_, 0);
v_isSharedCheck_5174_ = !lean_is_exclusive(v___x_5139_);
if (v_isSharedCheck_5174_ == 0)
{
v___x_5169_ = v___x_5139_;
v_isShared_5170_ = v_isSharedCheck_5174_;
goto v_resetjp_5168_;
}
else
{
lean_inc(v_a_5167_);
lean_dec(v___x_5139_);
v___x_5169_ = lean_box(0);
v_isShared_5170_ = v_isSharedCheck_5174_;
goto v_resetjp_5168_;
}
v_resetjp_5168_:
{
lean_object* v___x_5172_; 
if (v_isShared_5170_ == 0)
{
v___x_5172_ = v___x_5169_;
goto v_reusejp_5171_;
}
else
{
lean_object* v_reuseFailAlloc_5173_; 
v_reuseFailAlloc_5173_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5173_, 0, v_a_5167_);
v___x_5172_ = v_reuseFailAlloc_5173_;
goto v_reusejp_5171_;
}
v_reusejp_5171_:
{
return v___x_5172_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isProof___boxed(lean_object* v_e_5175_, lean_object* v_a_5176_, lean_object* v_a_5177_, lean_object* v_a_5178_, lean_object* v_a_5179_, lean_object* v_a_5180_){
_start:
{
lean_object* v_res_5181_; 
v_res_5181_ = l_Lean_Meta_isProof(v_e_5175_, v_a_5176_, v_a_5177_, v_a_5178_, v_a_5179_);
lean_dec(v_a_5179_);
lean_dec_ref(v_a_5178_);
lean_dec(v_a_5177_);
lean_dec_ref(v_a_5176_);
return v_res_5181_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(lean_object* v_x_5182_, lean_object* v_x_5183_){
_start:
{
switch(lean_obj_tag(v_x_5182_))
{
case 3:
{
lean_object* v___x_5189_; uint8_t v___x_5190_; 
v___x_5189_ = lean_unsigned_to_nat(0u);
v___x_5190_ = lean_nat_dec_eq(v_x_5183_, v___x_5189_);
lean_dec(v_x_5183_);
if (v___x_5190_ == 0)
{
goto v___jp_5185_;
}
else
{
uint8_t v___x_5191_; lean_object* v___x_5192_; lean_object* v___x_5193_; 
v___x_5191_ = 1;
v___x_5192_ = lean_box(v___x_5191_);
v___x_5193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5193_, 0, v___x_5192_);
return v___x_5193_;
}
}
case 7:
{
lean_object* v_body_5194_; lean_object* v_zero_5195_; uint8_t v_isZero_5196_; 
v_body_5194_ = lean_ctor_get(v_x_5182_, 2);
v_zero_5195_ = lean_unsigned_to_nat(0u);
v_isZero_5196_ = lean_nat_dec_eq(v_x_5183_, v_zero_5195_);
if (v_isZero_5196_ == 1)
{
uint8_t v___x_5197_; lean_object* v___x_5198_; lean_object* v___x_5199_; 
lean_dec(v_x_5183_);
v___x_5197_ = 0;
v___x_5198_ = lean_box(v___x_5197_);
v___x_5199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5199_, 0, v___x_5198_);
return v___x_5199_;
}
else
{
lean_object* v_one_5200_; lean_object* v_n_5201_; 
v_one_5200_ = lean_unsigned_to_nat(1u);
v_n_5201_ = lean_nat_sub(v_x_5183_, v_one_5200_);
lean_dec(v_x_5183_);
v_x_5182_ = v_body_5194_;
v_x_5183_ = v_n_5201_;
goto _start;
}
}
case 8:
{
lean_object* v_body_5203_; 
v_body_5203_ = lean_ctor_get(v_x_5182_, 3);
v_x_5182_ = v_body_5203_;
goto _start;
}
case 10:
{
lean_object* v_expr_5205_; 
v_expr_5205_ = lean_ctor_get(v_x_5182_, 1);
v_x_5182_ = v_expr_5205_;
goto _start;
}
default: 
{
lean_dec(v_x_5183_);
goto v___jp_5185_;
}
}
v___jp_5185_:
{
uint8_t v___x_5186_; lean_object* v___x_5187_; lean_object* v___x_5188_; 
v___x_5186_ = 2;
v___x_5187_ = lean_box(v___x_5186_);
v___x_5188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5188_, 0, v___x_5187_);
return v___x_5188_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg___boxed(lean_object* v_x_5207_, lean_object* v_x_5208_, lean_object* v_a_5209_){
_start:
{
lean_object* v_res_5210_; 
v_res_5210_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(v_x_5207_, v_x_5208_);
lean_dec_ref(v_x_5207_);
return v_res_5210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType(lean_object* v_x_5211_, lean_object* v_x_5212_, lean_object* v_a_5213_, lean_object* v_a_5214_, lean_object* v_a_5215_, lean_object* v_a_5216_){
_start:
{
lean_object* v___x_5218_; 
v___x_5218_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(v_x_5211_, v_x_5212_);
return v___x_5218_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___boxed(lean_object* v_x_5219_, lean_object* v_x_5220_, lean_object* v_a_5221_, lean_object* v_a_5222_, lean_object* v_a_5223_, lean_object* v_a_5224_, lean_object* v_a_5225_){
_start:
{
lean_object* v_res_5226_; 
v_res_5226_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType(v_x_5219_, v_x_5220_, v_a_5221_, v_a_5222_, v_a_5223_, v_a_5224_);
lean_dec(v_a_5224_);
lean_dec_ref(v_a_5223_);
lean_dec(v_a_5222_);
lean_dec_ref(v_a_5221_);
lean_dec_ref(v_x_5219_);
return v_res_5226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isTypeQuickApp(lean_object* v_x_5227_, lean_object* v_x_5228_, lean_object* v_a_5229_, lean_object* v_a_5230_, lean_object* v_a_5231_, lean_object* v_a_5232_){
_start:
{
switch(lean_obj_tag(v_x_5227_))
{
case 4:
{
lean_object* v_declName_5234_; lean_object* v_us_5235_; lean_object* v___x_5236_; 
v_declName_5234_ = lean_ctor_get(v_x_5227_, 0);
lean_inc(v_declName_5234_);
v_us_5235_ = lean_ctor_get(v_x_5227_, 1);
lean_inc(v_us_5235_);
lean_dec_ref_known(v_x_5227_, 2);
v___x_5236_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(v_declName_5234_, v_us_5235_, v_a_5229_, v_a_5230_, v_a_5231_, v_a_5232_);
if (lean_obj_tag(v___x_5236_) == 0)
{
lean_object* v_a_5237_; lean_object* v_fst_5238_; lean_object* v___x_5239_; 
v_a_5237_ = lean_ctor_get(v___x_5236_, 0);
lean_inc(v_a_5237_);
lean_dec_ref_known(v___x_5236_, 1);
v_fst_5238_ = lean_ctor_get(v_a_5237_, 0);
lean_inc(v_fst_5238_);
lean_dec(v_a_5237_);
v___x_5239_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(v_fst_5238_, v_x_5228_);
lean_dec(v_fst_5238_);
return v___x_5239_;
}
else
{
lean_object* v_a_5240_; lean_object* v___x_5242_; uint8_t v_isShared_5243_; uint8_t v_isSharedCheck_5247_; 
lean_dec(v_x_5228_);
v_a_5240_ = lean_ctor_get(v___x_5236_, 0);
v_isSharedCheck_5247_ = !lean_is_exclusive(v___x_5236_);
if (v_isSharedCheck_5247_ == 0)
{
v___x_5242_ = v___x_5236_;
v_isShared_5243_ = v_isSharedCheck_5247_;
goto v_resetjp_5241_;
}
else
{
lean_inc(v_a_5240_);
lean_dec(v___x_5236_);
v___x_5242_ = lean_box(0);
v_isShared_5243_ = v_isSharedCheck_5247_;
goto v_resetjp_5241_;
}
v_resetjp_5241_:
{
lean_object* v___x_5245_; 
if (v_isShared_5243_ == 0)
{
v___x_5245_ = v___x_5242_;
goto v_reusejp_5244_;
}
else
{
lean_object* v_reuseFailAlloc_5246_; 
v_reuseFailAlloc_5246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5246_, 0, v_a_5240_);
v___x_5245_ = v_reuseFailAlloc_5246_;
goto v_reusejp_5244_;
}
v_reusejp_5244_:
{
return v___x_5245_;
}
}
}
}
case 1:
{
lean_object* v_fvarId_5248_; lean_object* v___x_5249_; 
v_fvarId_5248_ = lean_ctor_get(v_x_5227_, 0);
lean_inc(v_fvarId_5248_);
lean_dec_ref_known(v_x_5227_, 1);
v___x_5249_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_5248_, v_a_5229_, v_a_5231_, v_a_5232_);
if (lean_obj_tag(v___x_5249_) == 0)
{
lean_object* v_a_5250_; lean_object* v___x_5251_; 
v_a_5250_ = lean_ctor_get(v___x_5249_, 0);
lean_inc(v_a_5250_);
lean_dec_ref_known(v___x_5249_, 1);
v___x_5251_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(v_a_5250_, v_x_5228_);
lean_dec(v_a_5250_);
return v___x_5251_;
}
else
{
lean_object* v_a_5252_; lean_object* v___x_5254_; uint8_t v_isShared_5255_; uint8_t v_isSharedCheck_5259_; 
lean_dec(v_x_5228_);
v_a_5252_ = lean_ctor_get(v___x_5249_, 0);
v_isSharedCheck_5259_ = !lean_is_exclusive(v___x_5249_);
if (v_isSharedCheck_5259_ == 0)
{
v___x_5254_ = v___x_5249_;
v_isShared_5255_ = v_isSharedCheck_5259_;
goto v_resetjp_5253_;
}
else
{
lean_inc(v_a_5252_);
lean_dec(v___x_5249_);
v___x_5254_ = lean_box(0);
v_isShared_5255_ = v_isSharedCheck_5259_;
goto v_resetjp_5253_;
}
v_resetjp_5253_:
{
lean_object* v___x_5257_; 
if (v_isShared_5255_ == 0)
{
v___x_5257_ = v___x_5254_;
goto v_reusejp_5256_;
}
else
{
lean_object* v_reuseFailAlloc_5258_; 
v_reuseFailAlloc_5258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5258_, 0, v_a_5252_);
v___x_5257_ = v_reuseFailAlloc_5258_;
goto v_reusejp_5256_;
}
v_reusejp_5256_:
{
return v___x_5257_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_5260_; lean_object* v___x_5261_; 
v_mvarId_5260_ = lean_ctor_get(v_x_5227_, 0);
lean_inc(v_mvarId_5260_);
lean_dec_ref_known(v_x_5227_, 1);
v___x_5261_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(v_mvarId_5260_, v_a_5229_, v_a_5230_, v_a_5231_, v_a_5232_);
if (lean_obj_tag(v___x_5261_) == 0)
{
lean_object* v_a_5262_; lean_object* v___x_5263_; 
v_a_5262_ = lean_ctor_get(v___x_5261_, 0);
lean_inc(v_a_5262_);
lean_dec_ref_known(v___x_5261_, 1);
v___x_5263_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(v_a_5262_, v_x_5228_);
lean_dec(v_a_5262_);
return v___x_5263_;
}
else
{
lean_object* v_a_5264_; lean_object* v___x_5266_; uint8_t v_isShared_5267_; uint8_t v_isSharedCheck_5271_; 
lean_dec(v_x_5228_);
v_a_5264_ = lean_ctor_get(v___x_5261_, 0);
v_isSharedCheck_5271_ = !lean_is_exclusive(v___x_5261_);
if (v_isSharedCheck_5271_ == 0)
{
v___x_5266_ = v___x_5261_;
v_isShared_5267_ = v_isSharedCheck_5271_;
goto v_resetjp_5265_;
}
else
{
lean_inc(v_a_5264_);
lean_dec(v___x_5261_);
v___x_5266_ = lean_box(0);
v_isShared_5267_ = v_isSharedCheck_5271_;
goto v_resetjp_5265_;
}
v_resetjp_5265_:
{
lean_object* v___x_5269_; 
if (v_isShared_5267_ == 0)
{
v___x_5269_ = v___x_5266_;
goto v_reusejp_5268_;
}
else
{
lean_object* v_reuseFailAlloc_5270_; 
v_reuseFailAlloc_5270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5270_, 0, v_a_5264_);
v___x_5269_ = v_reuseFailAlloc_5270_;
goto v_reusejp_5268_;
}
v_reusejp_5268_:
{
return v___x_5269_;
}
}
}
}
case 5:
{
lean_object* v_fn_5272_; lean_object* v___x_5273_; lean_object* v___x_5274_; 
v_fn_5272_ = lean_ctor_get(v_x_5227_, 0);
lean_inc_ref(v_fn_5272_);
lean_dec_ref_known(v_x_5227_, 2);
v___x_5273_ = lean_unsigned_to_nat(1u);
v___x_5274_ = lean_nat_add(v_x_5228_, v___x_5273_);
lean_dec(v_x_5228_);
v_x_5227_ = v_fn_5272_;
v_x_5228_ = v___x_5274_;
goto _start;
}
case 10:
{
lean_object* v_expr_5276_; 
v_expr_5276_ = lean_ctor_get(v_x_5227_, 1);
lean_inc_ref(v_expr_5276_);
lean_dec_ref_known(v_x_5227_, 2);
v_x_5227_ = v_expr_5276_;
goto _start;
}
case 8:
{
lean_object* v_body_5278_; 
v_body_5278_ = lean_ctor_get(v_x_5227_, 3);
lean_inc_ref(v_body_5278_);
lean_dec_ref_known(v_x_5227_, 4);
v_x_5227_ = v_body_5278_;
goto _start;
}
case 6:
{
lean_object* v_body_5280_; lean_object* v_zero_5281_; uint8_t v_isZero_5282_; 
v_body_5280_ = lean_ctor_get(v_x_5227_, 2);
lean_inc_ref(v_body_5280_);
lean_dec_ref_known(v_x_5227_, 3);
v_zero_5281_ = lean_unsigned_to_nat(0u);
v_isZero_5282_ = lean_nat_dec_eq(v_x_5228_, v_zero_5281_);
if (v_isZero_5282_ == 1)
{
uint8_t v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; 
lean_dec_ref(v_body_5280_);
lean_dec(v_x_5228_);
v___x_5283_ = 0;
v___x_5284_ = lean_box(v___x_5283_);
v___x_5285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5285_, 0, v___x_5284_);
return v___x_5285_;
}
else
{
lean_object* v_one_5286_; lean_object* v_n_5287_; 
v_one_5286_ = lean_unsigned_to_nat(1u);
v_n_5287_ = lean_nat_sub(v_x_5228_, v_one_5286_);
lean_dec(v_x_5228_);
v_x_5227_ = v_body_5280_;
v_x_5228_ = v_n_5287_;
goto _start;
}
}
default: 
{
uint8_t v___x_5289_; lean_object* v___x_5290_; lean_object* v___x_5291_; 
lean_dec(v_x_5228_);
lean_dec_ref(v_x_5227_);
v___x_5289_ = 2;
v___x_5290_ = lean_box(v___x_5289_);
v___x_5291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5291_, 0, v___x_5290_);
return v___x_5291_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_isTypeQuickApp___boxed(lean_object* v_x_5292_, lean_object* v_x_5293_, lean_object* v_a_5294_, lean_object* v_a_5295_, lean_object* v_a_5296_, lean_object* v_a_5297_, lean_object* v_a_5298_){
_start:
{
lean_object* v_res_5299_; 
v_res_5299_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isTypeQuickApp(v_x_5292_, v_x_5293_, v_a_5294_, v_a_5295_, v_a_5296_, v_a_5297_);
lean_dec(v_a_5297_);
lean_dec_ref(v_a_5296_);
lean_dec(v_a_5295_);
lean_dec_ref(v_a_5294_);
return v_res_5299_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeQuick(lean_object* v_x_5300_, lean_object* v_a_5301_, lean_object* v_a_5302_, lean_object* v_a_5303_, lean_object* v_a_5304_){
_start:
{
switch(lean_obj_tag(v_x_5300_))
{
case 1:
{
lean_object* v_fvarId_5306_; lean_object* v___x_5307_; 
v_fvarId_5306_ = lean_ctor_get(v_x_5300_, 0);
lean_inc(v_fvarId_5306_);
lean_dec_ref_known(v_x_5300_, 1);
v___x_5307_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferFVarType___redArg(v_fvarId_5306_, v_a_5301_, v_a_5303_, v_a_5304_);
if (lean_obj_tag(v___x_5307_) == 0)
{
lean_object* v_a_5308_; lean_object* v___x_5309_; lean_object* v___x_5310_; 
v_a_5308_ = lean_ctor_get(v___x_5307_, 0);
lean_inc(v_a_5308_);
lean_dec_ref_known(v___x_5307_, 1);
v___x_5309_ = lean_unsigned_to_nat(0u);
v___x_5310_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(v_a_5308_, v___x_5309_);
lean_dec(v_a_5308_);
return v___x_5310_;
}
else
{
lean_object* v_a_5311_; lean_object* v___x_5313_; uint8_t v_isShared_5314_; uint8_t v_isSharedCheck_5318_; 
v_a_5311_ = lean_ctor_get(v___x_5307_, 0);
v_isSharedCheck_5318_ = !lean_is_exclusive(v___x_5307_);
if (v_isSharedCheck_5318_ == 0)
{
v___x_5313_ = v___x_5307_;
v_isShared_5314_ = v_isSharedCheck_5318_;
goto v_resetjp_5312_;
}
else
{
lean_inc(v_a_5311_);
lean_dec(v___x_5307_);
v___x_5313_ = lean_box(0);
v_isShared_5314_ = v_isSharedCheck_5318_;
goto v_resetjp_5312_;
}
v_resetjp_5312_:
{
lean_object* v___x_5316_; 
if (v_isShared_5314_ == 0)
{
v___x_5316_ = v___x_5313_;
goto v_reusejp_5315_;
}
else
{
lean_object* v_reuseFailAlloc_5317_; 
v_reuseFailAlloc_5317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5317_, 0, v_a_5311_);
v___x_5316_ = v_reuseFailAlloc_5317_;
goto v_reusejp_5315_;
}
v_reusejp_5315_:
{
return v___x_5316_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_5319_; lean_object* v___x_5320_; 
v_mvarId_5319_ = lean_ctor_get(v_x_5300_, 0);
lean_inc(v_mvarId_5319_);
lean_dec_ref_known(v_x_5300_, 1);
v___x_5320_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferMVarType(v_mvarId_5319_, v_a_5301_, v_a_5302_, v_a_5303_, v_a_5304_);
if (lean_obj_tag(v___x_5320_) == 0)
{
lean_object* v_a_5321_; lean_object* v___x_5322_; lean_object* v___x_5323_; 
v_a_5321_ = lean_ctor_get(v___x_5320_, 0);
lean_inc(v_a_5321_);
lean_dec_ref_known(v___x_5320_, 1);
v___x_5322_ = lean_unsigned_to_nat(0u);
v___x_5323_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(v_a_5321_, v___x_5322_);
lean_dec(v_a_5321_);
return v___x_5323_;
}
else
{
lean_object* v_a_5324_; lean_object* v___x_5326_; uint8_t v_isShared_5327_; uint8_t v_isSharedCheck_5331_; 
v_a_5324_ = lean_ctor_get(v___x_5320_, 0);
v_isSharedCheck_5331_ = !lean_is_exclusive(v___x_5320_);
if (v_isSharedCheck_5331_ == 0)
{
v___x_5326_ = v___x_5320_;
v_isShared_5327_ = v_isSharedCheck_5331_;
goto v_resetjp_5325_;
}
else
{
lean_inc(v_a_5324_);
lean_dec(v___x_5320_);
v___x_5326_ = lean_box(0);
v_isShared_5327_ = v_isSharedCheck_5331_;
goto v_resetjp_5325_;
}
v_resetjp_5325_:
{
lean_object* v___x_5329_; 
if (v_isShared_5327_ == 0)
{
v___x_5329_ = v___x_5326_;
goto v_reusejp_5328_;
}
else
{
lean_object* v_reuseFailAlloc_5330_; 
v_reuseFailAlloc_5330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5330_, 0, v_a_5324_);
v___x_5329_ = v_reuseFailAlloc_5330_;
goto v_reusejp_5328_;
}
v_reusejp_5328_:
{
return v___x_5329_;
}
}
}
}
case 3:
{
uint8_t v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; 
lean_dec_ref_known(v_x_5300_, 1);
v___x_5332_ = 1;
v___x_5333_ = lean_box(v___x_5332_);
v___x_5334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5334_, 0, v___x_5333_);
return v___x_5334_;
}
case 4:
{
lean_object* v_declName_5335_; lean_object* v_us_5336_; lean_object* v___x_5337_; 
v_declName_5335_ = lean_ctor_get(v_x_5300_, 0);
lean_inc(v_declName_5335_);
v_us_5336_ = lean_ctor_get(v_x_5300_, 1);
lean_inc(v_us_5336_);
lean_dec_ref_known(v_x_5300_, 2);
v___x_5337_ = l___private_Lean_Meta_InferType_0__Lean_Meta_inferConstTypeLazy(v_declName_5335_, v_us_5336_, v_a_5301_, v_a_5302_, v_a_5303_, v_a_5304_);
if (lean_obj_tag(v___x_5337_) == 0)
{
lean_object* v_a_5338_; lean_object* v_fst_5339_; lean_object* v___x_5340_; lean_object* v___x_5341_; 
v_a_5338_ = lean_ctor_get(v___x_5337_, 0);
lean_inc(v_a_5338_);
lean_dec_ref_known(v___x_5337_, 1);
v_fst_5339_ = lean_ctor_get(v_a_5338_, 0);
lean_inc(v_fst_5339_);
lean_dec(v_a_5338_);
v___x_5340_ = lean_unsigned_to_nat(0u);
v___x_5341_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isArrowType___redArg(v_fst_5339_, v___x_5340_);
lean_dec(v_fst_5339_);
return v___x_5341_;
}
else
{
lean_object* v_a_5342_; lean_object* v___x_5344_; uint8_t v_isShared_5345_; uint8_t v_isSharedCheck_5349_; 
v_a_5342_ = lean_ctor_get(v___x_5337_, 0);
v_isSharedCheck_5349_ = !lean_is_exclusive(v___x_5337_);
if (v_isSharedCheck_5349_ == 0)
{
v___x_5344_ = v___x_5337_;
v_isShared_5345_ = v_isSharedCheck_5349_;
goto v_resetjp_5343_;
}
else
{
lean_inc(v_a_5342_);
lean_dec(v___x_5337_);
v___x_5344_ = lean_box(0);
v_isShared_5345_ = v_isSharedCheck_5349_;
goto v_resetjp_5343_;
}
v_resetjp_5343_:
{
lean_object* v___x_5347_; 
if (v_isShared_5345_ == 0)
{
v___x_5347_ = v___x_5344_;
goto v_reusejp_5346_;
}
else
{
lean_object* v_reuseFailAlloc_5348_; 
v_reuseFailAlloc_5348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5348_, 0, v_a_5342_);
v___x_5347_ = v_reuseFailAlloc_5348_;
goto v_reusejp_5346_;
}
v_reusejp_5346_:
{
return v___x_5347_;
}
}
}
}
case 5:
{
lean_object* v_fn_5350_; lean_object* v___x_5351_; lean_object* v___x_5352_; 
v_fn_5350_ = lean_ctor_get(v_x_5300_, 0);
lean_inc_ref(v_fn_5350_);
lean_dec_ref_known(v_x_5300_, 2);
v___x_5351_ = lean_unsigned_to_nat(1u);
v___x_5352_ = l___private_Lean_Meta_InferType_0__Lean_Meta_isTypeQuickApp(v_fn_5350_, v___x_5351_, v_a_5301_, v_a_5302_, v_a_5303_, v_a_5304_);
return v___x_5352_;
}
case 6:
{
uint8_t v___x_5353_; lean_object* v___x_5354_; lean_object* v___x_5355_; 
lean_dec_ref_known(v_x_5300_, 3);
v___x_5353_ = 0;
v___x_5354_ = lean_box(v___x_5353_);
v___x_5355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5355_, 0, v___x_5354_);
return v___x_5355_;
}
case 7:
{
uint8_t v___x_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; 
lean_dec_ref_known(v_x_5300_, 3);
v___x_5356_ = 1;
v___x_5357_ = lean_box(v___x_5356_);
v___x_5358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5358_, 0, v___x_5357_);
return v___x_5358_;
}
case 8:
{
lean_object* v_body_5359_; 
v_body_5359_ = lean_ctor_get(v_x_5300_, 3);
lean_inc_ref(v_body_5359_);
lean_dec_ref_known(v_x_5300_, 4);
v_x_5300_ = v_body_5359_;
goto _start;
}
case 9:
{
uint8_t v___x_5361_; lean_object* v___x_5362_; lean_object* v___x_5363_; 
lean_dec_ref_known(v_x_5300_, 1);
v___x_5361_ = 0;
v___x_5362_ = lean_box(v___x_5361_);
v___x_5363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5363_, 0, v___x_5362_);
return v___x_5363_;
}
case 10:
{
lean_object* v_expr_5364_; 
v_expr_5364_ = lean_ctor_get(v_x_5300_, 1);
lean_inc_ref(v_expr_5364_);
lean_dec_ref_known(v_x_5300_, 2);
v_x_5300_ = v_expr_5364_;
goto _start;
}
default: 
{
uint8_t v___x_5366_; lean_object* v___x_5367_; lean_object* v___x_5368_; 
lean_dec_ref(v_x_5300_);
v___x_5366_ = 2;
v___x_5367_ = lean_box(v___x_5366_);
v___x_5368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5368_, 0, v___x_5367_);
return v___x_5368_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeQuick___boxed(lean_object* v_x_5369_, lean_object* v_a_5370_, lean_object* v_a_5371_, lean_object* v_a_5372_, lean_object* v_a_5373_, lean_object* v_a_5374_){
_start:
{
lean_object* v_res_5375_; 
v_res_5375_ = l_Lean_Meta_isTypeQuick(v_x_5369_, v_a_5370_, v_a_5371_, v_a_5372_, v_a_5373_);
lean_dec(v_a_5373_);
lean_dec_ref(v_a_5372_);
lean_dec(v_a_5371_);
lean_dec_ref(v_a_5370_);
return v_res_5375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isType(lean_object* v_e_5376_, lean_object* v_a_5377_, lean_object* v_a_5378_, lean_object* v_a_5379_, lean_object* v_a_5380_){
_start:
{
lean_object* v___x_5382_; 
lean_inc_ref(v_e_5376_);
v___x_5382_ = l_Lean_Meta_isTypeQuick(v_e_5376_, v_a_5377_, v_a_5378_, v_a_5379_, v_a_5380_);
if (lean_obj_tag(v___x_5382_) == 0)
{
lean_object* v_a_5383_; lean_object* v___x_5385_; uint8_t v_isShared_5386_; uint8_t v_isSharedCheck_5432_; 
v_a_5383_ = lean_ctor_get(v___x_5382_, 0);
v_isSharedCheck_5432_ = !lean_is_exclusive(v___x_5382_);
if (v_isSharedCheck_5432_ == 0)
{
v___x_5385_ = v___x_5382_;
v_isShared_5386_ = v_isSharedCheck_5432_;
goto v_resetjp_5384_;
}
else
{
lean_inc(v_a_5383_);
lean_dec(v___x_5382_);
v___x_5385_ = lean_box(0);
v_isShared_5386_ = v_isSharedCheck_5432_;
goto v_resetjp_5384_;
}
v_resetjp_5384_:
{
uint8_t v___x_5387_; 
v___x_5387_ = lean_unbox(v_a_5383_);
lean_dec(v_a_5383_);
switch(v___x_5387_)
{
case 0:
{
uint8_t v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5391_; 
lean_dec_ref(v_e_5376_);
v___x_5388_ = 0;
v___x_5389_ = lean_box(v___x_5388_);
if (v_isShared_5386_ == 0)
{
lean_ctor_set(v___x_5385_, 0, v___x_5389_);
v___x_5391_ = v___x_5385_;
goto v_reusejp_5390_;
}
else
{
lean_object* v_reuseFailAlloc_5392_; 
v_reuseFailAlloc_5392_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5392_, 0, v___x_5389_);
v___x_5391_ = v_reuseFailAlloc_5392_;
goto v_reusejp_5390_;
}
v_reusejp_5390_:
{
return v___x_5391_;
}
}
case 1:
{
uint8_t v___x_5393_; lean_object* v___x_5394_; lean_object* v___x_5396_; 
lean_dec_ref(v_e_5376_);
v___x_5393_ = 1;
v___x_5394_ = lean_box(v___x_5393_);
if (v_isShared_5386_ == 0)
{
lean_ctor_set(v___x_5385_, 0, v___x_5394_);
v___x_5396_ = v___x_5385_;
goto v_reusejp_5395_;
}
else
{
lean_object* v_reuseFailAlloc_5397_; 
v_reuseFailAlloc_5397_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5397_, 0, v___x_5394_);
v___x_5396_ = v_reuseFailAlloc_5397_;
goto v_reusejp_5395_;
}
v_reusejp_5395_:
{
return v___x_5396_;
}
}
default: 
{
lean_object* v___x_5398_; 
lean_del_object(v___x_5385_);
v___x_5398_ = lean_infer_type(v_e_5376_, v_a_5377_, v_a_5378_, v_a_5379_, v_a_5380_);
if (lean_obj_tag(v___x_5398_) == 0)
{
lean_object* v_a_5399_; lean_object* v___x_5400_; 
v_a_5399_ = lean_ctor_get(v___x_5398_, 0);
lean_inc(v_a_5399_);
lean_dec_ref_known(v___x_5398_, 1);
v___x_5400_ = l_Lean_Meta_whnfD(v_a_5399_, v_a_5377_, v_a_5378_, v_a_5379_, v_a_5380_);
if (lean_obj_tag(v___x_5400_) == 0)
{
lean_object* v_a_5401_; lean_object* v___x_5403_; uint8_t v_isShared_5404_; uint8_t v_isSharedCheck_5415_; 
v_a_5401_ = lean_ctor_get(v___x_5400_, 0);
v_isSharedCheck_5415_ = !lean_is_exclusive(v___x_5400_);
if (v_isSharedCheck_5415_ == 0)
{
v___x_5403_ = v___x_5400_;
v_isShared_5404_ = v_isSharedCheck_5415_;
goto v_resetjp_5402_;
}
else
{
lean_inc(v_a_5401_);
lean_dec(v___x_5400_);
v___x_5403_ = lean_box(0);
v_isShared_5404_ = v_isSharedCheck_5415_;
goto v_resetjp_5402_;
}
v_resetjp_5402_:
{
if (lean_obj_tag(v_a_5401_) == 3)
{
uint8_t v___x_5405_; lean_object* v___x_5406_; lean_object* v___x_5408_; 
lean_dec_ref_known(v_a_5401_, 1);
v___x_5405_ = 1;
v___x_5406_ = lean_box(v___x_5405_);
if (v_isShared_5404_ == 0)
{
lean_ctor_set(v___x_5403_, 0, v___x_5406_);
v___x_5408_ = v___x_5403_;
goto v_reusejp_5407_;
}
else
{
lean_object* v_reuseFailAlloc_5409_; 
v_reuseFailAlloc_5409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5409_, 0, v___x_5406_);
v___x_5408_ = v_reuseFailAlloc_5409_;
goto v_reusejp_5407_;
}
v_reusejp_5407_:
{
return v___x_5408_;
}
}
else
{
uint8_t v___x_5410_; lean_object* v___x_5411_; lean_object* v___x_5413_; 
lean_dec(v_a_5401_);
v___x_5410_ = 0;
v___x_5411_ = lean_box(v___x_5410_);
if (v_isShared_5404_ == 0)
{
lean_ctor_set(v___x_5403_, 0, v___x_5411_);
v___x_5413_ = v___x_5403_;
goto v_reusejp_5412_;
}
else
{
lean_object* v_reuseFailAlloc_5414_; 
v_reuseFailAlloc_5414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5414_, 0, v___x_5411_);
v___x_5413_ = v_reuseFailAlloc_5414_;
goto v_reusejp_5412_;
}
v_reusejp_5412_:
{
return v___x_5413_;
}
}
}
}
else
{
lean_object* v_a_5416_; lean_object* v___x_5418_; uint8_t v_isShared_5419_; uint8_t v_isSharedCheck_5423_; 
v_a_5416_ = lean_ctor_get(v___x_5400_, 0);
v_isSharedCheck_5423_ = !lean_is_exclusive(v___x_5400_);
if (v_isSharedCheck_5423_ == 0)
{
v___x_5418_ = v___x_5400_;
v_isShared_5419_ = v_isSharedCheck_5423_;
goto v_resetjp_5417_;
}
else
{
lean_inc(v_a_5416_);
lean_dec(v___x_5400_);
v___x_5418_ = lean_box(0);
v_isShared_5419_ = v_isSharedCheck_5423_;
goto v_resetjp_5417_;
}
v_resetjp_5417_:
{
lean_object* v___x_5421_; 
if (v_isShared_5419_ == 0)
{
v___x_5421_ = v___x_5418_;
goto v_reusejp_5420_;
}
else
{
lean_object* v_reuseFailAlloc_5422_; 
v_reuseFailAlloc_5422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5422_, 0, v_a_5416_);
v___x_5421_ = v_reuseFailAlloc_5422_;
goto v_reusejp_5420_;
}
v_reusejp_5420_:
{
return v___x_5421_;
}
}
}
}
else
{
lean_object* v_a_5424_; lean_object* v___x_5426_; uint8_t v_isShared_5427_; uint8_t v_isSharedCheck_5431_; 
v_a_5424_ = lean_ctor_get(v___x_5398_, 0);
v_isSharedCheck_5431_ = !lean_is_exclusive(v___x_5398_);
if (v_isSharedCheck_5431_ == 0)
{
v___x_5426_ = v___x_5398_;
v_isShared_5427_ = v_isSharedCheck_5431_;
goto v_resetjp_5425_;
}
else
{
lean_inc(v_a_5424_);
lean_dec(v___x_5398_);
v___x_5426_ = lean_box(0);
v_isShared_5427_ = v_isSharedCheck_5431_;
goto v_resetjp_5425_;
}
v_resetjp_5425_:
{
lean_object* v___x_5429_; 
if (v_isShared_5427_ == 0)
{
v___x_5429_ = v___x_5426_;
goto v_reusejp_5428_;
}
else
{
lean_object* v_reuseFailAlloc_5430_; 
v_reuseFailAlloc_5430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5430_, 0, v_a_5424_);
v___x_5429_ = v_reuseFailAlloc_5430_;
goto v_reusejp_5428_;
}
v_reusejp_5428_:
{
return v___x_5429_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_5433_; lean_object* v___x_5435_; uint8_t v_isShared_5436_; uint8_t v_isSharedCheck_5440_; 
lean_dec_ref(v_e_5376_);
v_a_5433_ = lean_ctor_get(v___x_5382_, 0);
v_isSharedCheck_5440_ = !lean_is_exclusive(v___x_5382_);
if (v_isSharedCheck_5440_ == 0)
{
v___x_5435_ = v___x_5382_;
v_isShared_5436_ = v_isSharedCheck_5440_;
goto v_resetjp_5434_;
}
else
{
lean_inc(v_a_5433_);
lean_dec(v___x_5382_);
v___x_5435_ = lean_box(0);
v_isShared_5436_ = v_isSharedCheck_5440_;
goto v_resetjp_5434_;
}
v_resetjp_5434_:
{
lean_object* v___x_5438_; 
if (v_isShared_5436_ == 0)
{
v___x_5438_ = v___x_5435_;
goto v_reusejp_5437_;
}
else
{
lean_object* v_reuseFailAlloc_5439_; 
v_reuseFailAlloc_5439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5439_, 0, v_a_5433_);
v___x_5438_ = v_reuseFailAlloc_5439_;
goto v_reusejp_5437_;
}
v_reusejp_5437_:
{
return v___x_5438_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isType___boxed(lean_object* v_e_5441_, lean_object* v_a_5442_, lean_object* v_a_5443_, lean_object* v_a_5444_, lean_object* v_a_5445_, lean_object* v_a_5446_){
_start:
{
lean_object* v_res_5447_; 
v_res_5447_ = l_Lean_Meta_isType(v_e_5441_, v_a_5442_, v_a_5443_, v_a_5444_, v_a_5445_);
lean_dec(v_a_5445_);
lean_dec_ref(v_a_5444_);
lean_dec(v_a_5443_);
lean_dec_ref(v_a_5442_);
return v_res_5447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevelQuick(lean_object* v_x_5448_){
_start:
{
switch(lean_obj_tag(v_x_5448_))
{
case 7:
{
lean_object* v_body_5449_; 
v_body_5449_ = lean_ctor_get(v_x_5448_, 2);
v_x_5448_ = v_body_5449_;
goto _start;
}
case 3:
{
lean_object* v_u_5451_; lean_object* v___x_5452_; 
v_u_5451_ = lean_ctor_get(v_x_5448_, 0);
lean_inc(v_u_5451_);
v___x_5452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5452_, 0, v_u_5451_);
return v___x_5452_;
}
default: 
{
lean_object* v___x_5453_; 
v___x_5453_ = lean_box(0);
return v___x_5453_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevelQuick___boxed(lean_object* v_x_5454_){
_start:
{
lean_object* v_res_5455_; 
v_res_5455_ = l_Lean_Meta_typeFormerTypeLevelQuick(v_x_5454_);
lean_dec_ref(v_x_5454_);
return v_res_5455_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___lam__0___boxed(lean_object* v_xs_5456_, lean_object* v_body_5457_, lean_object* v_x_5458_, lean_object* v___y_5459_, lean_object* v___y_5460_, lean_object* v___y_5461_, lean_object* v___y_5462_, lean_object* v___y_5463_){
_start:
{
lean_object* v_res_5464_; 
v_res_5464_ = l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___lam__0(v_xs_5456_, v_body_5457_, v_x_5458_, v___y_5459_, v___y_5460_, v___y_5461_, v___y_5462_);
lean_dec(v___y_5462_);
lean_dec_ref(v___y_5461_);
lean_dec(v___y_5460_);
lean_dec_ref(v___y_5459_);
return v_res_5464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go(lean_object* v_type_5467_, lean_object* v_xs_5468_, lean_object* v_a_5469_, lean_object* v_a_5470_, lean_object* v_a_5471_, lean_object* v_a_5472_){
_start:
{
lean_object* v_l_5475_; 
switch(lean_obj_tag(v_type_5467_))
{
case 3:
{
lean_object* v_u_5478_; 
lean_dec_ref(v_xs_5468_);
v_u_5478_ = lean_ctor_get(v_type_5467_, 0);
lean_inc(v_u_5478_);
lean_dec_ref_known(v_type_5467_, 1);
v_l_5475_ = v_u_5478_;
goto v___jp_5474_;
}
case 7:
{
lean_object* v_binderName_5479_; lean_object* v_binderType_5480_; lean_object* v_body_5481_; uint8_t v_binderInfo_5482_; lean_object* v___f_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; 
v_binderName_5479_ = lean_ctor_get(v_type_5467_, 0);
lean_inc(v_binderName_5479_);
v_binderType_5480_ = lean_ctor_get(v_type_5467_, 1);
lean_inc_ref(v_binderType_5480_);
v_body_5481_ = lean_ctor_get(v_type_5467_, 2);
lean_inc_ref(v_body_5481_);
v_binderInfo_5482_ = lean_ctor_get_uint8(v_type_5467_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_5467_, 3);
lean_inc_ref(v_xs_5468_);
v___f_5483_ = lean_alloc_closure((void*)(l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___lam__0___boxed), 8, 2);
lean_closure_set(v___f_5483_, 0, v_xs_5468_);
lean_closure_set(v___f_5483_, 1, v_body_5481_);
v___x_5484_ = lean_expr_instantiate_rev(v_binderType_5480_, v_xs_5468_);
lean_dec_ref(v_xs_5468_);
lean_dec_ref(v_binderType_5480_);
v___x_5485_ = l_Lean_Meta_withLocalDeclNoLocalInstanceUpdate___redArg(v_binderName_5479_, v_binderInfo_5482_, v___x_5484_, v___f_5483_, v_a_5469_, v_a_5470_, v_a_5471_, v_a_5472_);
return v___x_5485_;
}
default: 
{
lean_object* v___x_5486_; lean_object* v___x_5487_; 
v___x_5486_ = lean_expr_instantiate_rev(v_type_5467_, v_xs_5468_);
lean_dec_ref(v_xs_5468_);
lean_dec_ref(v_type_5467_);
v___x_5487_ = l_Lean_Meta_whnfD(v___x_5486_, v_a_5469_, v_a_5470_, v_a_5471_, v_a_5472_);
if (lean_obj_tag(v___x_5487_) == 0)
{
lean_object* v_a_5488_; lean_object* v___x_5490_; uint8_t v_isShared_5491_; uint8_t v_isSharedCheck_5499_; 
v_a_5488_ = lean_ctor_get(v___x_5487_, 0);
v_isSharedCheck_5499_ = !lean_is_exclusive(v___x_5487_);
if (v_isSharedCheck_5499_ == 0)
{
v___x_5490_ = v___x_5487_;
v_isShared_5491_ = v_isSharedCheck_5499_;
goto v_resetjp_5489_;
}
else
{
lean_inc(v_a_5488_);
lean_dec(v___x_5487_);
v___x_5490_ = lean_box(0);
v_isShared_5491_ = v_isSharedCheck_5499_;
goto v_resetjp_5489_;
}
v_resetjp_5489_:
{
switch(lean_obj_tag(v_a_5488_))
{
case 3:
{
lean_object* v_u_5492_; 
lean_del_object(v___x_5490_);
v_u_5492_ = lean_ctor_get(v_a_5488_, 0);
lean_inc(v_u_5492_);
lean_dec_ref_known(v_a_5488_, 1);
v_l_5475_ = v_u_5492_;
goto v___jp_5474_;
}
case 7:
{
lean_object* v___x_5493_; 
lean_del_object(v___x_5490_);
v___x_5493_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___closed__0));
v_type_5467_ = v_a_5488_;
v_xs_5468_ = v___x_5493_;
goto _start;
}
default: 
{
lean_object* v___x_5495_; lean_object* v___x_5497_; 
lean_dec(v_a_5488_);
v___x_5495_ = lean_box(0);
if (v_isShared_5491_ == 0)
{
lean_ctor_set(v___x_5490_, 0, v___x_5495_);
v___x_5497_ = v___x_5490_;
goto v_reusejp_5496_;
}
else
{
lean_object* v_reuseFailAlloc_5498_; 
v_reuseFailAlloc_5498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5498_, 0, v___x_5495_);
v___x_5497_ = v_reuseFailAlloc_5498_;
goto v_reusejp_5496_;
}
v_reusejp_5496_:
{
return v___x_5497_;
}
}
}
}
}
else
{
lean_object* v_a_5500_; lean_object* v___x_5502_; uint8_t v_isShared_5503_; uint8_t v_isSharedCheck_5507_; 
v_a_5500_ = lean_ctor_get(v___x_5487_, 0);
v_isSharedCheck_5507_ = !lean_is_exclusive(v___x_5487_);
if (v_isSharedCheck_5507_ == 0)
{
v___x_5502_ = v___x_5487_;
v_isShared_5503_ = v_isSharedCheck_5507_;
goto v_resetjp_5501_;
}
else
{
lean_inc(v_a_5500_);
lean_dec(v___x_5487_);
v___x_5502_ = lean_box(0);
v_isShared_5503_ = v_isSharedCheck_5507_;
goto v_resetjp_5501_;
}
v_resetjp_5501_:
{
lean_object* v___x_5505_; 
if (v_isShared_5503_ == 0)
{
v___x_5505_ = v___x_5502_;
goto v_reusejp_5504_;
}
else
{
lean_object* v_reuseFailAlloc_5506_; 
v_reuseFailAlloc_5506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5506_, 0, v_a_5500_);
v___x_5505_ = v_reuseFailAlloc_5506_;
goto v_reusejp_5504_;
}
v_reusejp_5504_:
{
return v___x_5505_;
}
}
}
}
}
v___jp_5474_:
{
lean_object* v___x_5476_; lean_object* v___x_5477_; 
v___x_5476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5476_, 0, v_l_5475_);
v___x_5477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5477_, 0, v___x_5476_);
return v___x_5477_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___lam__0(lean_object* v_xs_5508_, lean_object* v_body_5509_, lean_object* v_x_5510_, lean_object* v___y_5511_, lean_object* v___y_5512_, lean_object* v___y_5513_, lean_object* v___y_5514_){
_start:
{
lean_object* v___x_5516_; lean_object* v___x_5517_; 
v___x_5516_ = lean_array_push(v_xs_5508_, v_x_5510_);
v___x_5517_ = l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go(v_body_5509_, v___x_5516_, v___y_5511_, v___y_5512_, v___y_5513_, v___y_5514_);
return v___x_5517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___boxed(lean_object* v_type_5518_, lean_object* v_xs_5519_, lean_object* v_a_5520_, lean_object* v_a_5521_, lean_object* v_a_5522_, lean_object* v_a_5523_, lean_object* v_a_5524_){
_start:
{
lean_object* v_res_5525_; 
v_res_5525_ = l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go(v_type_5518_, v_xs_5519_, v_a_5520_, v_a_5521_, v_a_5522_, v_a_5523_);
lean_dec(v_a_5523_);
lean_dec_ref(v_a_5522_);
lean_dec(v_a_5521_);
lean_dec_ref(v_a_5520_);
return v_res_5525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevel___lam__0(lean_object* v_a_5526_, lean_object* v_cache_5527_, lean_object* v_a_x3f_5528_){
_start:
{
lean_object* v___x_5530_; lean_object* v_mctx_5531_; lean_object* v_zetaDeltaFVarIds_5532_; lean_object* v_postponed_5533_; lean_object* v_diag_5534_; lean_object* v___x_5536_; uint8_t v_isShared_5537_; uint8_t v_isSharedCheck_5544_; 
v___x_5530_ = lean_st_ref_take(v_a_5526_);
v_mctx_5531_ = lean_ctor_get(v___x_5530_, 0);
v_zetaDeltaFVarIds_5532_ = lean_ctor_get(v___x_5530_, 2);
v_postponed_5533_ = lean_ctor_get(v___x_5530_, 3);
v_diag_5534_ = lean_ctor_get(v___x_5530_, 4);
v_isSharedCheck_5544_ = !lean_is_exclusive(v___x_5530_);
if (v_isSharedCheck_5544_ == 0)
{
lean_object* v_unused_5545_; 
v_unused_5545_ = lean_ctor_get(v___x_5530_, 1);
lean_dec(v_unused_5545_);
v___x_5536_ = v___x_5530_;
v_isShared_5537_ = v_isSharedCheck_5544_;
goto v_resetjp_5535_;
}
else
{
lean_inc(v_diag_5534_);
lean_inc(v_postponed_5533_);
lean_inc(v_zetaDeltaFVarIds_5532_);
lean_inc(v_mctx_5531_);
lean_dec(v___x_5530_);
v___x_5536_ = lean_box(0);
v_isShared_5537_ = v_isSharedCheck_5544_;
goto v_resetjp_5535_;
}
v_resetjp_5535_:
{
lean_object* v___x_5538_; lean_object* v___x_5540_; 
v___x_5538_ = lean_box(0);
if (v_isShared_5537_ == 0)
{
lean_ctor_set(v___x_5536_, 1, v_cache_5527_);
v___x_5540_ = v___x_5536_;
goto v_reusejp_5539_;
}
else
{
lean_object* v_reuseFailAlloc_5543_; 
v_reuseFailAlloc_5543_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5543_, 0, v_mctx_5531_);
lean_ctor_set(v_reuseFailAlloc_5543_, 1, v_cache_5527_);
lean_ctor_set(v_reuseFailAlloc_5543_, 2, v_zetaDeltaFVarIds_5532_);
lean_ctor_set(v_reuseFailAlloc_5543_, 3, v_postponed_5533_);
lean_ctor_set(v_reuseFailAlloc_5543_, 4, v_diag_5534_);
v___x_5540_ = v_reuseFailAlloc_5543_;
goto v_reusejp_5539_;
}
v_reusejp_5539_:
{
lean_object* v___x_5541_; lean_object* v___x_5542_; 
v___x_5541_ = lean_st_ref_put(v_a_5526_, v___x_5540_);
v___x_5542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5542_, 0, v___x_5538_);
return v___x_5542_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevel___lam__0___boxed(lean_object* v_a_5546_, lean_object* v_cache_5547_, lean_object* v_a_x3f_5548_, lean_object* v___y_5549_){
_start:
{
lean_object* v_res_5550_; 
v_res_5550_ = l_Lean_Meta_typeFormerTypeLevel___lam__0(v_a_5546_, v_cache_5547_, v_a_x3f_5548_);
lean_dec(v_a_x3f_5548_);
lean_dec(v_a_5546_);
return v_res_5550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevel(lean_object* v_type_5551_, lean_object* v_a_5552_, lean_object* v_a_5553_, lean_object* v_a_5554_, lean_object* v_a_5555_){
_start:
{
lean_object* v___x_5557_; 
v___x_5557_ = l_Lean_Meta_typeFormerTypeLevelQuick(v_type_5551_);
if (lean_obj_tag(v___x_5557_) == 0)
{
lean_object* v___x_5558_; lean_object* v___x_5559_; lean_object* v_cache_5560_; lean_object* v___x_5561_; 
v___x_5558_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go___closed__0));
v___x_5559_ = lean_st_ref_get(v_a_5553_);
v_cache_5560_ = lean_ctor_get(v___x_5559_, 1);
lean_inc_ref(v_cache_5560_);
lean_dec(v___x_5559_);
v___x_5561_ = l___private_Lean_Meta_InferType_0__Lean_Meta_typeFormerTypeLevel_go(v_type_5551_, v___x_5558_, v_a_5552_, v_a_5553_, v_a_5554_, v_a_5555_);
if (lean_obj_tag(v___x_5561_) == 0)
{
lean_object* v_a_5562_; lean_object* v___x_5564_; uint8_t v_isShared_5565_; uint8_t v_isSharedCheck_5578_; 
v_a_5562_ = lean_ctor_get(v___x_5561_, 0);
v_isSharedCheck_5578_ = !lean_is_exclusive(v___x_5561_);
if (v_isSharedCheck_5578_ == 0)
{
v___x_5564_ = v___x_5561_;
v_isShared_5565_ = v_isSharedCheck_5578_;
goto v_resetjp_5563_;
}
else
{
lean_inc(v_a_5562_);
lean_dec(v___x_5561_);
v___x_5564_ = lean_box(0);
v_isShared_5565_ = v_isSharedCheck_5578_;
goto v_resetjp_5563_;
}
v_resetjp_5563_:
{
lean_object* v___x_5567_; 
lean_inc(v_a_5562_);
if (v_isShared_5565_ == 0)
{
lean_ctor_set_tag(v___x_5564_, 1);
v___x_5567_ = v___x_5564_;
goto v_reusejp_5566_;
}
else
{
lean_object* v_reuseFailAlloc_5577_; 
v_reuseFailAlloc_5577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5577_, 0, v_a_5562_);
v___x_5567_ = v_reuseFailAlloc_5577_;
goto v_reusejp_5566_;
}
v_reusejp_5566_:
{
lean_object* v___x_5568_; lean_object* v___x_5570_; uint8_t v_isShared_5571_; uint8_t v_isSharedCheck_5575_; 
v___x_5568_ = l_Lean_Meta_typeFormerTypeLevel___lam__0(v_a_5553_, v_cache_5560_, v___x_5567_);
lean_dec_ref(v___x_5567_);
v_isSharedCheck_5575_ = !lean_is_exclusive(v___x_5568_);
if (v_isSharedCheck_5575_ == 0)
{
lean_object* v_unused_5576_; 
v_unused_5576_ = lean_ctor_get(v___x_5568_, 0);
lean_dec(v_unused_5576_);
v___x_5570_ = v___x_5568_;
v_isShared_5571_ = v_isSharedCheck_5575_;
goto v_resetjp_5569_;
}
else
{
lean_dec(v___x_5568_);
v___x_5570_ = lean_box(0);
v_isShared_5571_ = v_isSharedCheck_5575_;
goto v_resetjp_5569_;
}
v_resetjp_5569_:
{
lean_object* v___x_5573_; 
if (v_isShared_5571_ == 0)
{
lean_ctor_set(v___x_5570_, 0, v_a_5562_);
v___x_5573_ = v___x_5570_;
goto v_reusejp_5572_;
}
else
{
lean_object* v_reuseFailAlloc_5574_; 
v_reuseFailAlloc_5574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5574_, 0, v_a_5562_);
v___x_5573_ = v_reuseFailAlloc_5574_;
goto v_reusejp_5572_;
}
v_reusejp_5572_:
{
return v___x_5573_;
}
}
}
}
}
else
{
lean_object* v_a_5579_; lean_object* v___x_5580_; lean_object* v___x_5581_; lean_object* v___x_5583_; uint8_t v_isShared_5584_; uint8_t v_isSharedCheck_5588_; 
v_a_5579_ = lean_ctor_get(v___x_5561_, 0);
lean_inc(v_a_5579_);
lean_dec_ref_known(v___x_5561_, 1);
v___x_5580_ = lean_box(0);
v___x_5581_ = l_Lean_Meta_typeFormerTypeLevel___lam__0(v_a_5553_, v_cache_5560_, v___x_5580_);
v_isSharedCheck_5588_ = !lean_is_exclusive(v___x_5581_);
if (v_isSharedCheck_5588_ == 0)
{
lean_object* v_unused_5589_; 
v_unused_5589_ = lean_ctor_get(v___x_5581_, 0);
lean_dec(v_unused_5589_);
v___x_5583_ = v___x_5581_;
v_isShared_5584_ = v_isSharedCheck_5588_;
goto v_resetjp_5582_;
}
else
{
lean_dec(v___x_5581_);
v___x_5583_ = lean_box(0);
v_isShared_5584_ = v_isSharedCheck_5588_;
goto v_resetjp_5582_;
}
v_resetjp_5582_:
{
lean_object* v___x_5586_; 
if (v_isShared_5584_ == 0)
{
lean_ctor_set_tag(v___x_5583_, 1);
lean_ctor_set(v___x_5583_, 0, v_a_5579_);
v___x_5586_ = v___x_5583_;
goto v_reusejp_5585_;
}
else
{
lean_object* v_reuseFailAlloc_5587_; 
v_reuseFailAlloc_5587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5587_, 0, v_a_5579_);
v___x_5586_ = v_reuseFailAlloc_5587_;
goto v_reusejp_5585_;
}
v_reusejp_5585_:
{
return v___x_5586_;
}
}
}
}
else
{
lean_object* v___x_5590_; 
lean_dec_ref(v_type_5551_);
v___x_5590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5590_, 0, v___x_5557_);
return v___x_5590_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_typeFormerTypeLevel___boxed(lean_object* v_type_5591_, lean_object* v_a_5592_, lean_object* v_a_5593_, lean_object* v_a_5594_, lean_object* v_a_5595_, lean_object* v_a_5596_){
_start:
{
lean_object* v_res_5597_; 
v_res_5597_ = l_Lean_Meta_typeFormerTypeLevel(v_type_5591_, v_a_5592_, v_a_5593_, v_a_5594_, v_a_5595_);
lean_dec(v_a_5595_);
lean_dec_ref(v_a_5594_);
lean_dec(v_a_5593_);
lean_dec_ref(v_a_5592_);
return v_res_5597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeFormerType(lean_object* v_type_5598_, lean_object* v_a_5599_, lean_object* v_a_5600_, lean_object* v_a_5601_, lean_object* v_a_5602_){
_start:
{
lean_object* v___x_5604_; 
v___x_5604_ = l_Lean_Meta_typeFormerTypeLevel(v_type_5598_, v_a_5599_, v_a_5600_, v_a_5601_, v_a_5602_);
if (lean_obj_tag(v___x_5604_) == 0)
{
lean_object* v_a_5605_; lean_object* v___x_5607_; uint8_t v_isShared_5608_; uint8_t v_isSharedCheck_5619_; 
v_a_5605_ = lean_ctor_get(v___x_5604_, 0);
v_isSharedCheck_5619_ = !lean_is_exclusive(v___x_5604_);
if (v_isSharedCheck_5619_ == 0)
{
v___x_5607_ = v___x_5604_;
v_isShared_5608_ = v_isSharedCheck_5619_;
goto v_resetjp_5606_;
}
else
{
lean_inc(v_a_5605_);
lean_dec(v___x_5604_);
v___x_5607_ = lean_box(0);
v_isShared_5608_ = v_isSharedCheck_5619_;
goto v_resetjp_5606_;
}
v_resetjp_5606_:
{
if (lean_obj_tag(v_a_5605_) == 0)
{
uint8_t v___x_5609_; lean_object* v___x_5610_; lean_object* v___x_5612_; 
v___x_5609_ = 0;
v___x_5610_ = lean_box(v___x_5609_);
if (v_isShared_5608_ == 0)
{
lean_ctor_set(v___x_5607_, 0, v___x_5610_);
v___x_5612_ = v___x_5607_;
goto v_reusejp_5611_;
}
else
{
lean_object* v_reuseFailAlloc_5613_; 
v_reuseFailAlloc_5613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5613_, 0, v___x_5610_);
v___x_5612_ = v_reuseFailAlloc_5613_;
goto v_reusejp_5611_;
}
v_reusejp_5611_:
{
return v___x_5612_;
}
}
else
{
uint8_t v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5617_; 
lean_dec_ref_known(v_a_5605_, 1);
v___x_5614_ = 1;
v___x_5615_ = lean_box(v___x_5614_);
if (v_isShared_5608_ == 0)
{
lean_ctor_set(v___x_5607_, 0, v___x_5615_);
v___x_5617_ = v___x_5607_;
goto v_reusejp_5616_;
}
else
{
lean_object* v_reuseFailAlloc_5618_; 
v_reuseFailAlloc_5618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5618_, 0, v___x_5615_);
v___x_5617_ = v_reuseFailAlloc_5618_;
goto v_reusejp_5616_;
}
v_reusejp_5616_:
{
return v___x_5617_;
}
}
}
}
else
{
lean_object* v_a_5620_; lean_object* v___x_5622_; uint8_t v_isShared_5623_; uint8_t v_isSharedCheck_5627_; 
v_a_5620_ = lean_ctor_get(v___x_5604_, 0);
v_isSharedCheck_5627_ = !lean_is_exclusive(v___x_5604_);
if (v_isSharedCheck_5627_ == 0)
{
v___x_5622_ = v___x_5604_;
v_isShared_5623_ = v_isSharedCheck_5627_;
goto v_resetjp_5621_;
}
else
{
lean_inc(v_a_5620_);
lean_dec(v___x_5604_);
v___x_5622_ = lean_box(0);
v_isShared_5623_ = v_isSharedCheck_5627_;
goto v_resetjp_5621_;
}
v_resetjp_5621_:
{
lean_object* v___x_5625_; 
if (v_isShared_5623_ == 0)
{
v___x_5625_ = v___x_5622_;
goto v_reusejp_5624_;
}
else
{
lean_object* v_reuseFailAlloc_5626_; 
v_reuseFailAlloc_5626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5626_, 0, v_a_5620_);
v___x_5625_ = v_reuseFailAlloc_5626_;
goto v_reusejp_5624_;
}
v_reusejp_5624_:
{
return v___x_5625_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeFormerType___boxed(lean_object* v_type_5628_, lean_object* v_a_5629_, lean_object* v_a_5630_, lean_object* v_a_5631_, lean_object* v_a_5632_, lean_object* v_a_5633_){
_start:
{
lean_object* v_res_5634_; 
v_res_5634_ = l_Lean_Meta_isTypeFormerType(v_type_5628_, v_a_5629_, v_a_5630_, v_a_5631_, v_a_5632_);
lean_dec(v_a_5632_);
lean_dec_ref(v_a_5631_);
lean_dec(v_a_5630_);
lean_dec_ref(v_a_5629_);
return v_res_5634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isPropFormerType(lean_object* v_type_5635_, lean_object* v_a_5636_, lean_object* v_a_5637_, lean_object* v_a_5638_, lean_object* v_a_5639_){
_start:
{
lean_object* v___x_5641_; 
v___x_5641_ = l_Lean_Meta_typeFormerTypeLevel(v_type_5635_, v_a_5636_, v_a_5637_, v_a_5638_, v_a_5639_);
if (lean_obj_tag(v___x_5641_) == 0)
{
lean_object* v_a_5642_; lean_object* v___x_5644_; uint8_t v_isShared_5645_; uint8_t v_isSharedCheck_5657_; 
v_a_5642_ = lean_ctor_get(v___x_5641_, 0);
v_isSharedCheck_5657_ = !lean_is_exclusive(v___x_5641_);
if (v_isSharedCheck_5657_ == 0)
{
v___x_5644_ = v___x_5641_;
v_isShared_5645_ = v_isSharedCheck_5657_;
goto v_resetjp_5643_;
}
else
{
lean_inc(v_a_5642_);
lean_dec(v___x_5641_);
v___x_5644_ = lean_box(0);
v_isShared_5645_ = v_isSharedCheck_5657_;
goto v_resetjp_5643_;
}
v_resetjp_5643_:
{
if (lean_obj_tag(v_a_5642_) == 1)
{
lean_object* v_val_5646_; uint8_t v___x_5647_; lean_object* v___x_5648_; lean_object* v___x_5650_; 
v_val_5646_ = lean_ctor_get(v_a_5642_, 0);
lean_inc(v_val_5646_);
lean_dec_ref_known(v_a_5642_, 1);
v___x_5647_ = l_Lean_Level_isAlwaysZero(v_val_5646_);
lean_dec(v_val_5646_);
v___x_5648_ = lean_box(v___x_5647_);
if (v_isShared_5645_ == 0)
{
lean_ctor_set(v___x_5644_, 0, v___x_5648_);
v___x_5650_ = v___x_5644_;
goto v_reusejp_5649_;
}
else
{
lean_object* v_reuseFailAlloc_5651_; 
v_reuseFailAlloc_5651_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5651_, 0, v___x_5648_);
v___x_5650_ = v_reuseFailAlloc_5651_;
goto v_reusejp_5649_;
}
v_reusejp_5649_:
{
return v___x_5650_;
}
}
else
{
uint8_t v___x_5652_; lean_object* v___x_5653_; lean_object* v___x_5655_; 
lean_dec(v_a_5642_);
v___x_5652_ = 0;
v___x_5653_ = lean_box(v___x_5652_);
if (v_isShared_5645_ == 0)
{
lean_ctor_set(v___x_5644_, 0, v___x_5653_);
v___x_5655_ = v___x_5644_;
goto v_reusejp_5654_;
}
else
{
lean_object* v_reuseFailAlloc_5656_; 
v_reuseFailAlloc_5656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5656_, 0, v___x_5653_);
v___x_5655_ = v_reuseFailAlloc_5656_;
goto v_reusejp_5654_;
}
v_reusejp_5654_:
{
return v___x_5655_;
}
}
}
}
else
{
lean_object* v_a_5658_; lean_object* v___x_5660_; uint8_t v_isShared_5661_; uint8_t v_isSharedCheck_5665_; 
v_a_5658_ = lean_ctor_get(v___x_5641_, 0);
v_isSharedCheck_5665_ = !lean_is_exclusive(v___x_5641_);
if (v_isSharedCheck_5665_ == 0)
{
v___x_5660_ = v___x_5641_;
v_isShared_5661_ = v_isSharedCheck_5665_;
goto v_resetjp_5659_;
}
else
{
lean_inc(v_a_5658_);
lean_dec(v___x_5641_);
v___x_5660_ = lean_box(0);
v_isShared_5661_ = v_isSharedCheck_5665_;
goto v_resetjp_5659_;
}
v_resetjp_5659_:
{
lean_object* v___x_5663_; 
if (v_isShared_5661_ == 0)
{
v___x_5663_ = v___x_5660_;
goto v_reusejp_5662_;
}
else
{
lean_object* v_reuseFailAlloc_5664_; 
v_reuseFailAlloc_5664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5664_, 0, v_a_5658_);
v___x_5663_ = v_reuseFailAlloc_5664_;
goto v_reusejp_5662_;
}
v_reusejp_5662_:
{
return v___x_5663_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isPropFormerType___boxed(lean_object* v_type_5666_, lean_object* v_a_5667_, lean_object* v_a_5668_, lean_object* v_a_5669_, lean_object* v_a_5670_, lean_object* v_a_5671_){
_start:
{
lean_object* v_res_5672_; 
v_res_5672_ = l_Lean_Meta_isPropFormerType(v_type_5666_, v_a_5667_, v_a_5668_, v_a_5669_, v_a_5670_);
lean_dec(v_a_5670_);
lean_dec_ref(v_a_5669_);
lean_dec(v_a_5668_);
lean_dec_ref(v_a_5667_);
return v_res_5672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeFormer(lean_object* v_e_5673_, lean_object* v_a_5674_, lean_object* v_a_5675_, lean_object* v_a_5676_, lean_object* v_a_5677_){
_start:
{
lean_object* v___x_5679_; 
v___x_5679_ = lean_infer_type(v_e_5673_, v_a_5674_, v_a_5675_, v_a_5676_, v_a_5677_);
if (lean_obj_tag(v___x_5679_) == 0)
{
lean_object* v_a_5680_; lean_object* v___x_5681_; 
v_a_5680_ = lean_ctor_get(v___x_5679_, 0);
lean_inc(v_a_5680_);
lean_dec_ref_known(v___x_5679_, 1);
v___x_5681_ = l_Lean_Meta_isTypeFormerType(v_a_5680_, v_a_5674_, v_a_5675_, v_a_5676_, v_a_5677_);
return v___x_5681_;
}
else
{
lean_object* v_a_5682_; lean_object* v___x_5684_; uint8_t v_isShared_5685_; uint8_t v_isSharedCheck_5689_; 
v_a_5682_ = lean_ctor_get(v___x_5679_, 0);
v_isSharedCheck_5689_ = !lean_is_exclusive(v___x_5679_);
if (v_isSharedCheck_5689_ == 0)
{
v___x_5684_ = v___x_5679_;
v_isShared_5685_ = v_isSharedCheck_5689_;
goto v_resetjp_5683_;
}
else
{
lean_inc(v_a_5682_);
lean_dec(v___x_5679_);
v___x_5684_ = lean_box(0);
v_isShared_5685_ = v_isSharedCheck_5689_;
goto v_resetjp_5683_;
}
v_resetjp_5683_:
{
lean_object* v___x_5687_; 
if (v_isShared_5685_ == 0)
{
v___x_5687_ = v___x_5684_;
goto v_reusejp_5686_;
}
else
{
lean_object* v_reuseFailAlloc_5688_; 
v_reuseFailAlloc_5688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5688_, 0, v_a_5682_);
v___x_5687_ = v_reuseFailAlloc_5688_;
goto v_reusejp_5686_;
}
v_reusejp_5686_:
{
return v___x_5687_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeFormer___boxed(lean_object* v_e_5690_, lean_object* v_a_5691_, lean_object* v_a_5692_, lean_object* v_a_5693_, lean_object* v_a_5694_, lean_object* v_a_5695_){
_start:
{
lean_object* v_res_5696_; 
v_res_5696_ = l_Lean_Meta_isTypeFormer(v_e_5690_, v_a_5691_, v_a_5692_, v_a_5693_, v_a_5694_);
lean_dec(v_a_5694_);
lean_dec_ref(v_a_5693_);
lean_dec(v_a_5692_);
lean_dec_ref(v_a_5691_);
return v_res_5696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___redArg(lean_object* v_type_5697_, lean_object* v_maxFVars_x3f_5698_, lean_object* v_k_5699_, uint8_t v_cleanupAnnotations_5700_, uint8_t v_whnfType_5701_, lean_object* v___y_5702_, lean_object* v___y_5703_, lean_object* v___y_5704_, lean_object* v___y_5705_){
_start:
{
lean_object* v___f_5707_; lean_object* v___x_5708_; 
v___f_5707_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_InferType_0__Lean_Meta_inferForallType_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_5707_, 0, v_k_5699_);
v___x_5708_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_5697_, v_maxFVars_x3f_5698_, v___f_5707_, v_cleanupAnnotations_5700_, v_whnfType_5701_, v___y_5702_, v___y_5703_, v___y_5704_, v___y_5705_);
if (lean_obj_tag(v___x_5708_) == 0)
{
lean_object* v_a_5709_; lean_object* v___x_5711_; uint8_t v_isShared_5712_; uint8_t v_isSharedCheck_5716_; 
v_a_5709_ = lean_ctor_get(v___x_5708_, 0);
v_isSharedCheck_5716_ = !lean_is_exclusive(v___x_5708_);
if (v_isSharedCheck_5716_ == 0)
{
v___x_5711_ = v___x_5708_;
v_isShared_5712_ = v_isSharedCheck_5716_;
goto v_resetjp_5710_;
}
else
{
lean_inc(v_a_5709_);
lean_dec(v___x_5708_);
v___x_5711_ = lean_box(0);
v_isShared_5712_ = v_isSharedCheck_5716_;
goto v_resetjp_5710_;
}
v_resetjp_5710_:
{
lean_object* v___x_5714_; 
if (v_isShared_5712_ == 0)
{
v___x_5714_ = v___x_5711_;
goto v_reusejp_5713_;
}
else
{
lean_object* v_reuseFailAlloc_5715_; 
v_reuseFailAlloc_5715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5715_, 0, v_a_5709_);
v___x_5714_ = v_reuseFailAlloc_5715_;
goto v_reusejp_5713_;
}
v_reusejp_5713_:
{
return v___x_5714_;
}
}
}
else
{
lean_object* v_a_5717_; lean_object* v___x_5719_; uint8_t v_isShared_5720_; uint8_t v_isSharedCheck_5724_; 
v_a_5717_ = lean_ctor_get(v___x_5708_, 0);
v_isSharedCheck_5724_ = !lean_is_exclusive(v___x_5708_);
if (v_isSharedCheck_5724_ == 0)
{
v___x_5719_ = v___x_5708_;
v_isShared_5720_ = v_isSharedCheck_5724_;
goto v_resetjp_5718_;
}
else
{
lean_inc(v_a_5717_);
lean_dec(v___x_5708_);
v___x_5719_ = lean_box(0);
v_isShared_5720_ = v_isSharedCheck_5724_;
goto v_resetjp_5718_;
}
v_resetjp_5718_:
{
lean_object* v___x_5722_; 
if (v_isShared_5720_ == 0)
{
v___x_5722_ = v___x_5719_;
goto v_reusejp_5721_;
}
else
{
lean_object* v_reuseFailAlloc_5723_; 
v_reuseFailAlloc_5723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5723_, 0, v_a_5717_);
v___x_5722_ = v_reuseFailAlloc_5723_;
goto v_reusejp_5721_;
}
v_reusejp_5721_:
{
return v___x_5722_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___redArg___boxed(lean_object* v_type_5725_, lean_object* v_maxFVars_x3f_5726_, lean_object* v_k_5727_, lean_object* v_cleanupAnnotations_5728_, lean_object* v_whnfType_5729_, lean_object* v___y_5730_, lean_object* v___y_5731_, lean_object* v___y_5732_, lean_object* v___y_5733_, lean_object* v___y_5734_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_5735_; uint8_t v_whnfType_boxed_5736_; lean_object* v_res_5737_; 
v_cleanupAnnotations_boxed_5735_ = lean_unbox(v_cleanupAnnotations_5728_);
v_whnfType_boxed_5736_ = lean_unbox(v_whnfType_5729_);
v_res_5737_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___redArg(v_type_5725_, v_maxFVars_x3f_5726_, v_k_5727_, v_cleanupAnnotations_boxed_5735_, v_whnfType_boxed_5736_, v___y_5730_, v___y_5731_, v___y_5732_, v___y_5733_);
lean_dec(v___y_5733_);
lean_dec_ref(v___y_5732_);
lean_dec(v___y_5731_);
lean_dec_ref(v___y_5730_);
return v_res_5737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4(lean_object* v_00_u03b1_5738_, lean_object* v_type_5739_, lean_object* v_maxFVars_x3f_5740_, lean_object* v_k_5741_, uint8_t v_cleanupAnnotations_5742_, uint8_t v_whnfType_5743_, lean_object* v___y_5744_, lean_object* v___y_5745_, lean_object* v___y_5746_, lean_object* v___y_5747_){
_start:
{
lean_object* v___x_5749_; 
v___x_5749_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___redArg(v_type_5739_, v_maxFVars_x3f_5740_, v_k_5741_, v_cleanupAnnotations_5742_, v_whnfType_5743_, v___y_5744_, v___y_5745_, v___y_5746_, v___y_5747_);
return v___x_5749_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___boxed(lean_object* v_00_u03b1_5750_, lean_object* v_type_5751_, lean_object* v_maxFVars_x3f_5752_, lean_object* v_k_5753_, lean_object* v_cleanupAnnotations_5754_, lean_object* v_whnfType_5755_, lean_object* v___y_5756_, lean_object* v___y_5757_, lean_object* v___y_5758_, lean_object* v___y_5759_, lean_object* v___y_5760_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_5761_; uint8_t v_whnfType_boxed_5762_; lean_object* v_res_5763_; 
v_cleanupAnnotations_boxed_5761_ = lean_unbox(v_cleanupAnnotations_5754_);
v_whnfType_boxed_5762_ = lean_unbox(v_whnfType_5755_);
v_res_5763_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4(v_00_u03b1_5750_, v_type_5751_, v_maxFVars_x3f_5752_, v_k_5753_, v_cleanupAnnotations_boxed_5761_, v_whnfType_boxed_5762_, v___y_5756_, v___y_5757_, v___y_5758_, v___y_5759_);
lean_dec(v___y_5759_);
lean_dec_ref(v___y_5758_);
lean_dec(v___y_5757_);
lean_dec_ref(v___y_5756_);
return v_res_5763_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0_spec__0(lean_object* v_a_5764_, lean_object* v_as_5765_, size_t v_i_5766_, size_t v_stop_5767_){
_start:
{
uint8_t v___x_5768_; 
v___x_5768_ = lean_usize_dec_eq(v_i_5766_, v_stop_5767_);
if (v___x_5768_ == 0)
{
lean_object* v___x_5769_; uint8_t v___x_5770_; 
v___x_5769_ = lean_array_uget_borrowed(v_as_5765_, v_i_5766_);
v___x_5770_ = lean_expr_eqv(v_a_5764_, v___x_5769_);
if (v___x_5770_ == 0)
{
size_t v___x_5771_; size_t v___x_5772_; 
v___x_5771_ = ((size_t)1ULL);
v___x_5772_ = lean_usize_add(v_i_5766_, v___x_5771_);
v_i_5766_ = v___x_5772_;
goto _start;
}
else
{
return v___x_5770_;
}
}
else
{
uint8_t v___x_5774_; 
v___x_5774_ = 0;
return v___x_5774_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0_spec__0___boxed(lean_object* v_a_5775_, lean_object* v_as_5776_, lean_object* v_i_5777_, lean_object* v_stop_5778_){
_start:
{
size_t v_i_boxed_5779_; size_t v_stop_boxed_5780_; uint8_t v_res_5781_; lean_object* v_r_5782_; 
v_i_boxed_5779_ = lean_unbox_usize(v_i_5777_);
lean_dec(v_i_5777_);
v_stop_boxed_5780_ = lean_unbox_usize(v_stop_5778_);
lean_dec(v_stop_5778_);
v_res_5781_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0_spec__0(v_a_5775_, v_as_5776_, v_i_boxed_5779_, v_stop_boxed_5780_);
lean_dec_ref(v_as_5776_);
lean_dec_ref(v_a_5775_);
v_r_5782_ = lean_box(v_res_5781_);
return v_r_5782_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0(lean_object* v_as_5783_, lean_object* v_a_5784_){
_start:
{
lean_object* v___x_5785_; lean_object* v___x_5786_; uint8_t v___x_5787_; 
v___x_5785_ = lean_unsigned_to_nat(0u);
v___x_5786_ = lean_array_get_size(v_as_5783_);
v___x_5787_ = lean_nat_dec_lt(v___x_5785_, v___x_5786_);
if (v___x_5787_ == 0)
{
return v___x_5787_;
}
else
{
size_t v___x_5788_; size_t v___x_5789_; uint8_t v___x_5790_; 
v___x_5788_ = ((size_t)0ULL);
v___x_5789_ = lean_usize_of_nat(v___x_5786_);
v___x_5790_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0_spec__0(v_a_5784_, v_as_5783_, v___x_5788_, v___x_5789_);
return v___x_5790_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0___boxed(lean_object* v_as_5791_, lean_object* v_a_5792_){
_start:
{
uint8_t v_res_5793_; lean_object* v_r_5794_; 
v_res_5793_ = l_Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0(v_as_5791_, v_a_5792_);
lean_dec_ref(v_a_5792_);
lean_dec_ref(v_as_5791_);
v_r_5794_ = lean_box(v_res_5793_);
return v_r_5794_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2(lean_object* v_xs_5795_, lean_object* v_e_5796_){
_start:
{
uint8_t v___x_5797_; lean_object* v_d_5799_; lean_object* v_b_5800_; 
v___x_5797_ = l_Lean_Expr_hasFVar(v_e_5796_);
if (v___x_5797_ == 0)
{
lean_dec_ref(v_e_5796_);
return v___x_5797_;
}
else
{
switch(lean_obj_tag(v_e_5796_))
{
case 7:
{
lean_object* v_binderType_5803_; lean_object* v_body_5804_; 
v_binderType_5803_ = lean_ctor_get(v_e_5796_, 1);
lean_inc_ref(v_binderType_5803_);
v_body_5804_ = lean_ctor_get(v_e_5796_, 2);
lean_inc_ref(v_body_5804_);
lean_dec_ref_known(v_e_5796_, 3);
v_d_5799_ = v_binderType_5803_;
v_b_5800_ = v_body_5804_;
goto v___jp_5798_;
}
case 6:
{
lean_object* v_binderType_5805_; lean_object* v_body_5806_; 
v_binderType_5805_ = lean_ctor_get(v_e_5796_, 1);
lean_inc_ref(v_binderType_5805_);
v_body_5806_ = lean_ctor_get(v_e_5796_, 2);
lean_inc_ref(v_body_5806_);
lean_dec_ref_known(v_e_5796_, 3);
v_d_5799_ = v_binderType_5805_;
v_b_5800_ = v_body_5806_;
goto v___jp_5798_;
}
case 10:
{
lean_object* v_expr_5807_; 
v_expr_5807_ = lean_ctor_get(v_e_5796_, 1);
lean_inc_ref(v_expr_5807_);
lean_dec_ref_known(v_e_5796_, 2);
v_e_5796_ = v_expr_5807_;
goto _start;
}
case 8:
{
lean_object* v_type_5809_; lean_object* v_value_5810_; lean_object* v_body_5811_; uint8_t v___x_5812_; 
v_type_5809_ = lean_ctor_get(v_e_5796_, 1);
lean_inc_ref(v_type_5809_);
v_value_5810_ = lean_ctor_get(v_e_5796_, 2);
lean_inc_ref(v_value_5810_);
v_body_5811_ = lean_ctor_get(v_e_5796_, 3);
lean_inc_ref(v_body_5811_);
lean_dec_ref_known(v_e_5796_, 4);
v___x_5812_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2(v_xs_5795_, v_type_5809_);
if (v___x_5812_ == 0)
{
uint8_t v___x_5813_; 
v___x_5813_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2(v_xs_5795_, v_value_5810_);
if (v___x_5813_ == 0)
{
v_e_5796_ = v_body_5811_;
goto _start;
}
else
{
lean_dec_ref(v_body_5811_);
return v___x_5797_;
}
}
else
{
lean_dec_ref(v_body_5811_);
lean_dec_ref(v_value_5810_);
return v___x_5797_;
}
}
case 5:
{
lean_object* v_fn_5815_; lean_object* v_arg_5816_; uint8_t v___x_5817_; 
v_fn_5815_ = lean_ctor_get(v_e_5796_, 0);
lean_inc_ref(v_fn_5815_);
v_arg_5816_ = lean_ctor_get(v_e_5796_, 1);
lean_inc_ref(v_arg_5816_);
lean_dec_ref_known(v_e_5796_, 2);
v___x_5817_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2(v_xs_5795_, v_fn_5815_);
if (v___x_5817_ == 0)
{
v_e_5796_ = v_arg_5816_;
goto _start;
}
else
{
lean_dec_ref(v_arg_5816_);
return v___x_5797_;
}
}
case 11:
{
lean_object* v_struct_5819_; 
v_struct_5819_ = lean_ctor_get(v_e_5796_, 2);
lean_inc_ref(v_struct_5819_);
lean_dec_ref_known(v_e_5796_, 3);
v_e_5796_ = v_struct_5819_;
goto _start;
}
case 1:
{
lean_object* v_fvarId_5821_; lean_object* v___x_5822_; uint8_t v___x_5823_; 
v_fvarId_5821_ = lean_ctor_get(v_e_5796_, 0);
lean_inc(v_fvarId_5821_);
lean_dec_ref_known(v_e_5796_, 1);
v___x_5822_ = l_Lean_Expr_fvar___override(v_fvarId_5821_);
v___x_5823_ = l_Array_contains___at___00Lean_Meta_arrowDomainsN_spec__0(v_xs_5795_, v___x_5822_);
lean_dec_ref(v___x_5822_);
return v___x_5823_;
}
default: 
{
uint8_t v___x_5824_; 
lean_dec_ref(v_e_5796_);
v___x_5824_ = 0;
return v___x_5824_;
}
}
}
v___jp_5798_:
{
uint8_t v___x_5801_; 
v___x_5801_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2(v_xs_5795_, v_d_5799_);
if (v___x_5801_ == 0)
{
v_e_5796_ = v_b_5800_;
goto _start;
}
else
{
lean_dec_ref(v_b_5800_);
return v___x_5797_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2___boxed(lean_object* v_xs_5825_, lean_object* v_e_5826_){
_start:
{
uint8_t v_res_5827_; lean_object* v_r_5828_; 
v_res_5827_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2(v_xs_5825_, v_e_5826_);
lean_dec_ref(v_xs_5825_);
v_r_5828_ = lean_box(v_res_5827_);
return v_r_5828_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__1(void){
_start:
{
lean_object* v___x_5830_; lean_object* v___x_5831_; 
v___x_5830_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__0));
v___x_5831_ = l_Lean_stringToMessageData(v___x_5830_);
return v___x_5831_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__3(void){
_start:
{
lean_object* v___x_5833_; lean_object* v___x_5834_; 
v___x_5833_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__2));
v___x_5834_ = l_Lean_stringToMessageData(v___x_5833_);
return v___x_5834_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3(lean_object* v_xs_5835_, lean_object* v_type_5836_, lean_object* v_as_5837_, size_t v_sz_5838_, size_t v_i_5839_, lean_object* v_b_5840_, lean_object* v___y_5841_, lean_object* v___y_5842_, lean_object* v___y_5843_, lean_object* v___y_5844_){
_start:
{
lean_object* v_a_5847_; uint8_t v___x_5851_; 
v___x_5851_ = lean_usize_dec_lt(v_i_5839_, v_sz_5838_);
if (v___x_5851_ == 0)
{
lean_object* v___x_5852_; 
lean_dec_ref(v_type_5836_);
v___x_5852_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5852_, 0, v_b_5840_);
return v___x_5852_;
}
else
{
lean_object* v___x_5853_; lean_object* v_a_5854_; uint8_t v___x_5855_; 
v___x_5853_ = lean_box(0);
v_a_5854_ = lean_array_uget_borrowed(v_as_5837_, v_i_5839_);
lean_inc(v_a_5854_);
v___x_5855_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyFVar_visit___at___00Lean_Meta_arrowDomainsN_spec__2(v_xs_5835_, v_a_5854_);
if (v___x_5855_ == 0)
{
v_a_5847_ = v___x_5853_;
goto v___jp_5846_;
}
else
{
lean_object* v___x_5856_; lean_object* v___x_5857_; lean_object* v___x_5858_; lean_object* v___x_5859_; lean_object* v___x_5860_; lean_object* v___x_5861_; lean_object* v___x_5862_; lean_object* v___x_5863_; 
v___x_5856_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__1);
lean_inc(v_a_5854_);
v___x_5857_ = l_Lean_MessageData_ofExpr(v_a_5854_);
v___x_5858_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5858_, 0, v___x_5856_);
lean_ctor_set(v___x_5858_, 1, v___x_5857_);
v___x_5859_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___closed__3);
v___x_5860_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5860_, 0, v___x_5858_);
lean_ctor_set(v___x_5860_, 1, v___x_5859_);
lean_inc_ref(v_type_5836_);
v___x_5861_ = l_Lean_MessageData_ofExpr(v_type_5836_);
v___x_5862_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5862_, 0, v___x_5860_);
lean_ctor_set(v___x_5862_, 1, v___x_5861_);
v___x_5863_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_5862_, v___y_5841_, v___y_5842_, v___y_5843_, v___y_5844_);
if (lean_obj_tag(v___x_5863_) == 0)
{
lean_dec_ref_known(v___x_5863_, 1);
v_a_5847_ = v___x_5853_;
goto v___jp_5846_;
}
else
{
lean_dec_ref(v_type_5836_);
return v___x_5863_;
}
}
}
v___jp_5846_:
{
size_t v___x_5848_; size_t v___x_5849_; 
v___x_5848_ = ((size_t)1ULL);
v___x_5849_ = lean_usize_add(v_i_5839_, v___x_5848_);
v_i_5839_ = v___x_5849_;
v_b_5840_ = v_a_5847_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3___boxed(lean_object* v_xs_5864_, lean_object* v_type_5865_, lean_object* v_as_5866_, lean_object* v_sz_5867_, lean_object* v_i_5868_, lean_object* v_b_5869_, lean_object* v___y_5870_, lean_object* v___y_5871_, lean_object* v___y_5872_, lean_object* v___y_5873_, lean_object* v___y_5874_){
_start:
{
size_t v_sz_boxed_5875_; size_t v_i_boxed_5876_; lean_object* v_res_5877_; 
v_sz_boxed_5875_ = lean_unbox_usize(v_sz_5867_);
lean_dec(v_sz_5867_);
v_i_boxed_5876_ = lean_unbox_usize(v_i_5868_);
lean_dec(v_i_5868_);
v_res_5877_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3(v_xs_5864_, v_type_5865_, v_as_5866_, v_sz_boxed_5875_, v_i_boxed_5876_, v_b_5869_, v___y_5870_, v___y_5871_, v___y_5872_, v___y_5873_);
lean_dec(v___y_5873_);
lean_dec_ref(v___y_5872_);
lean_dec(v___y_5871_);
lean_dec_ref(v___y_5870_);
lean_dec_ref(v_as_5866_);
lean_dec_ref(v_xs_5864_);
return v_res_5877_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_arrowDomainsN_spec__1(size_t v_sz_5878_, size_t v_i_5879_, lean_object* v_bs_5880_, lean_object* v___y_5881_, lean_object* v___y_5882_, lean_object* v___y_5883_, lean_object* v___y_5884_){
_start:
{
uint8_t v___x_5886_; 
v___x_5886_ = lean_usize_dec_lt(v_i_5879_, v_sz_5878_);
if (v___x_5886_ == 0)
{
lean_object* v___x_5887_; 
v___x_5887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5887_, 0, v_bs_5880_);
return v___x_5887_;
}
else
{
lean_object* v_v_5888_; lean_object* v___x_5889_; lean_object* v_bs_x27_5890_; lean_object* v___x_5891_; 
v_v_5888_ = lean_array_uget(v_bs_5880_, v_i_5879_);
v___x_5889_ = lean_unsigned_to_nat(0u);
v_bs_x27_5890_ = lean_array_uset(v_bs_5880_, v_i_5879_, v___x_5889_);
v___x_5891_ = lean_infer_type(v_v_5888_, v___y_5881_, v___y_5882_, v___y_5883_, v___y_5884_);
if (lean_obj_tag(v___x_5891_) == 0)
{
lean_object* v_a_5892_; size_t v___x_5893_; size_t v___x_5894_; lean_object* v___x_5895_; 
v_a_5892_ = lean_ctor_get(v___x_5891_, 0);
lean_inc(v_a_5892_);
lean_dec_ref_known(v___x_5891_, 1);
v___x_5893_ = ((size_t)1ULL);
v___x_5894_ = lean_usize_add(v_i_5879_, v___x_5893_);
v___x_5895_ = lean_array_uset(v_bs_x27_5890_, v_i_5879_, v_a_5892_);
v_i_5879_ = v___x_5894_;
v_bs_5880_ = v___x_5895_;
goto _start;
}
else
{
lean_object* v_a_5897_; lean_object* v___x_5899_; uint8_t v_isShared_5900_; uint8_t v_isSharedCheck_5904_; 
lean_dec_ref(v_bs_x27_5890_);
v_a_5897_ = lean_ctor_get(v___x_5891_, 0);
v_isSharedCheck_5904_ = !lean_is_exclusive(v___x_5891_);
if (v_isSharedCheck_5904_ == 0)
{
v___x_5899_ = v___x_5891_;
v_isShared_5900_ = v_isSharedCheck_5904_;
goto v_resetjp_5898_;
}
else
{
lean_inc(v_a_5897_);
lean_dec(v___x_5891_);
v___x_5899_ = lean_box(0);
v_isShared_5900_ = v_isSharedCheck_5904_;
goto v_resetjp_5898_;
}
v_resetjp_5898_:
{
lean_object* v___x_5902_; 
if (v_isShared_5900_ == 0)
{
v___x_5902_ = v___x_5899_;
goto v_reusejp_5901_;
}
else
{
lean_object* v_reuseFailAlloc_5903_; 
v_reuseFailAlloc_5903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5903_, 0, v_a_5897_);
v___x_5902_ = v_reuseFailAlloc_5903_;
goto v_reusejp_5901_;
}
v_reusejp_5901_:
{
return v___x_5902_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_arrowDomainsN_spec__1___boxed(lean_object* v_sz_5905_, lean_object* v_i_5906_, lean_object* v_bs_5907_, lean_object* v___y_5908_, lean_object* v___y_5909_, lean_object* v___y_5910_, lean_object* v___y_5911_, lean_object* v___y_5912_){
_start:
{
size_t v_sz_boxed_5913_; size_t v_i_boxed_5914_; lean_object* v_res_5915_; 
v_sz_boxed_5913_ = lean_unbox_usize(v_sz_5905_);
lean_dec(v_sz_5905_);
v_i_boxed_5914_ = lean_unbox_usize(v_i_5906_);
lean_dec(v_i_5906_);
v_res_5915_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_arrowDomainsN_spec__1(v_sz_boxed_5913_, v_i_boxed_5914_, v_bs_5907_, v___y_5908_, v___y_5909_, v___y_5910_, v___y_5911_);
lean_dec(v___y_5911_);
lean_dec_ref(v___y_5910_);
lean_dec(v___y_5909_);
lean_dec_ref(v___y_5908_);
return v_res_5915_;
}
}
static lean_object* _init_l_Lean_Meta_arrowDomainsN___lam__0___closed__1(void){
_start:
{
lean_object* v___x_5917_; lean_object* v___x_5918_; 
v___x_5917_ = ((lean_object*)(l_Lean_Meta_arrowDomainsN___lam__0___closed__0));
v___x_5918_ = l_Lean_stringToMessageData(v___x_5917_);
return v___x_5918_;
}
}
static lean_object* _init_l_Lean_Meta_arrowDomainsN___lam__0___closed__3(void){
_start:
{
lean_object* v___x_5920_; lean_object* v___x_5921_; 
v___x_5920_ = ((lean_object*)(l_Lean_Meta_arrowDomainsN___lam__0___closed__2));
v___x_5921_ = l_Lean_stringToMessageData(v___x_5920_);
return v___x_5921_;
}
}
static lean_object* _init_l_Lean_Meta_arrowDomainsN___lam__0___closed__5(void){
_start:
{
lean_object* v___x_5923_; lean_object* v___x_5924_; 
v___x_5923_ = ((lean_object*)(l_Lean_Meta_arrowDomainsN___lam__0___closed__4));
v___x_5924_ = l_Lean_stringToMessageData(v___x_5923_);
return v___x_5924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_arrowDomainsN___lam__0(lean_object* v_type_5925_, lean_object* v_n_5926_, lean_object* v_xs_5927_, lean_object* v_x_5928_, lean_object* v___y_5929_, lean_object* v___y_5930_, lean_object* v___y_5931_, lean_object* v___y_5932_){
_start:
{
lean_object* v___x_5958_; uint8_t v___x_5959_; 
v___x_5958_ = lean_array_get_size(v_xs_5927_);
v___x_5959_ = lean_nat_dec_eq(v___x_5958_, v_n_5926_);
if (v___x_5959_ == 0)
{
lean_object* v___x_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; lean_object* v___x_5966_; lean_object* v___x_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; lean_object* v___x_5970_; lean_object* v___x_5971_; lean_object* v_a_5972_; lean_object* v___x_5974_; uint8_t v_isShared_5975_; uint8_t v_isSharedCheck_5979_; 
lean_dec_ref(v_xs_5927_);
v___x_5960_ = lean_obj_once(&l_Lean_Meta_arrowDomainsN___lam__0___closed__1, &l_Lean_Meta_arrowDomainsN___lam__0___closed__1_once, _init_l_Lean_Meta_arrowDomainsN___lam__0___closed__1);
v___x_5961_ = l_Lean_MessageData_ofExpr(v_type_5925_);
v___x_5962_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5962_, 0, v___x_5960_);
lean_ctor_set(v___x_5962_, 1, v___x_5961_);
v___x_5963_ = lean_obj_once(&l_Lean_Meta_arrowDomainsN___lam__0___closed__3, &l_Lean_Meta_arrowDomainsN___lam__0___closed__3_once, _init_l_Lean_Meta_arrowDomainsN___lam__0___closed__3);
v___x_5964_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5964_, 0, v___x_5962_);
lean_ctor_set(v___x_5964_, 1, v___x_5963_);
v___x_5965_ = l_Nat_reprFast(v_n_5926_);
v___x_5966_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5966_, 0, v___x_5965_);
v___x_5967_ = l_Lean_MessageData_ofFormat(v___x_5966_);
v___x_5968_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5968_, 0, v___x_5964_);
lean_ctor_set(v___x_5968_, 1, v___x_5967_);
v___x_5969_ = lean_obj_once(&l_Lean_Meta_arrowDomainsN___lam__0___closed__5, &l_Lean_Meta_arrowDomainsN___lam__0___closed__5_once, _init_l_Lean_Meta_arrowDomainsN___lam__0___closed__5);
v___x_5970_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_5970_, 0, v___x_5968_);
lean_ctor_set(v___x_5970_, 1, v___x_5969_);
v___x_5971_ = l_Lean_throwError___at___00Lean_Meta_throwFunctionExpected_spec__0___redArg(v___x_5970_, v___y_5929_, v___y_5930_, v___y_5931_, v___y_5932_);
v_a_5972_ = lean_ctor_get(v___x_5971_, 0);
v_isSharedCheck_5979_ = !lean_is_exclusive(v___x_5971_);
if (v_isSharedCheck_5979_ == 0)
{
v___x_5974_ = v___x_5971_;
v_isShared_5975_ = v_isSharedCheck_5979_;
goto v_resetjp_5973_;
}
else
{
lean_inc(v_a_5972_);
lean_dec(v___x_5971_);
v___x_5974_ = lean_box(0);
v_isShared_5975_ = v_isSharedCheck_5979_;
goto v_resetjp_5973_;
}
v_resetjp_5973_:
{
lean_object* v___x_5977_; 
if (v_isShared_5975_ == 0)
{
v___x_5977_ = v___x_5974_;
goto v_reusejp_5976_;
}
else
{
lean_object* v_reuseFailAlloc_5978_; 
v_reuseFailAlloc_5978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5978_, 0, v_a_5972_);
v___x_5977_ = v_reuseFailAlloc_5978_;
goto v_reusejp_5976_;
}
v_reusejp_5976_:
{
return v___x_5977_;
}
}
}
else
{
goto v___jp_5934_;
}
v___jp_5934_:
{
size_t v_sz_5935_; size_t v___x_5936_; lean_object* v___x_5937_; 
v_sz_5935_ = lean_array_size(v_xs_5927_);
v___x_5936_ = ((size_t)0ULL);
lean_inc_ref(v_xs_5927_);
v___x_5937_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_arrowDomainsN_spec__1(v_sz_5935_, v___x_5936_, v_xs_5927_, v___y_5929_, v___y_5930_, v___y_5931_, v___y_5932_);
if (lean_obj_tag(v___x_5937_) == 0)
{
lean_object* v_a_5938_; lean_object* v___x_5939_; size_t v_sz_5940_; lean_object* v___x_5941_; 
v_a_5938_ = lean_ctor_get(v___x_5937_, 0);
lean_inc(v_a_5938_);
lean_dec_ref_known(v___x_5937_, 1);
v___x_5939_ = lean_box(0);
v_sz_5940_ = lean_array_size(v_a_5938_);
v___x_5941_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_arrowDomainsN_spec__3(v_xs_5927_, v_type_5925_, v_a_5938_, v_sz_5940_, v___x_5936_, v___x_5939_, v___y_5929_, v___y_5930_, v___y_5931_, v___y_5932_);
lean_dec_ref(v_xs_5927_);
if (lean_obj_tag(v___x_5941_) == 0)
{
lean_object* v___x_5943_; uint8_t v_isShared_5944_; uint8_t v_isSharedCheck_5948_; 
v_isSharedCheck_5948_ = !lean_is_exclusive(v___x_5941_);
if (v_isSharedCheck_5948_ == 0)
{
lean_object* v_unused_5949_; 
v_unused_5949_ = lean_ctor_get(v___x_5941_, 0);
lean_dec(v_unused_5949_);
v___x_5943_ = v___x_5941_;
v_isShared_5944_ = v_isSharedCheck_5948_;
goto v_resetjp_5942_;
}
else
{
lean_dec(v___x_5941_);
v___x_5943_ = lean_box(0);
v_isShared_5944_ = v_isSharedCheck_5948_;
goto v_resetjp_5942_;
}
v_resetjp_5942_:
{
lean_object* v___x_5946_; 
if (v_isShared_5944_ == 0)
{
lean_ctor_set(v___x_5943_, 0, v_a_5938_);
v___x_5946_ = v___x_5943_;
goto v_reusejp_5945_;
}
else
{
lean_object* v_reuseFailAlloc_5947_; 
v_reuseFailAlloc_5947_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5947_, 0, v_a_5938_);
v___x_5946_ = v_reuseFailAlloc_5947_;
goto v_reusejp_5945_;
}
v_reusejp_5945_:
{
return v___x_5946_;
}
}
}
else
{
lean_object* v_a_5950_; lean_object* v___x_5952_; uint8_t v_isShared_5953_; uint8_t v_isSharedCheck_5957_; 
lean_dec(v_a_5938_);
v_a_5950_ = lean_ctor_get(v___x_5941_, 0);
v_isSharedCheck_5957_ = !lean_is_exclusive(v___x_5941_);
if (v_isSharedCheck_5957_ == 0)
{
v___x_5952_ = v___x_5941_;
v_isShared_5953_ = v_isSharedCheck_5957_;
goto v_resetjp_5951_;
}
else
{
lean_inc(v_a_5950_);
lean_dec(v___x_5941_);
v___x_5952_ = lean_box(0);
v_isShared_5953_ = v_isSharedCheck_5957_;
goto v_resetjp_5951_;
}
v_resetjp_5951_:
{
lean_object* v___x_5955_; 
if (v_isShared_5953_ == 0)
{
v___x_5955_ = v___x_5952_;
goto v_reusejp_5954_;
}
else
{
lean_object* v_reuseFailAlloc_5956_; 
v_reuseFailAlloc_5956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5956_, 0, v_a_5950_);
v___x_5955_ = v_reuseFailAlloc_5956_;
goto v_reusejp_5954_;
}
v_reusejp_5954_:
{
return v___x_5955_;
}
}
}
}
else
{
lean_dec_ref(v_xs_5927_);
lean_dec_ref(v_type_5925_);
return v___x_5937_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_arrowDomainsN___lam__0___boxed(lean_object* v_type_5980_, lean_object* v_n_5981_, lean_object* v_xs_5982_, lean_object* v_x_5983_, lean_object* v___y_5984_, lean_object* v___y_5985_, lean_object* v___y_5986_, lean_object* v___y_5987_, lean_object* v___y_5988_){
_start:
{
lean_object* v_res_5989_; 
v_res_5989_ = l_Lean_Meta_arrowDomainsN___lam__0(v_type_5980_, v_n_5981_, v_xs_5982_, v_x_5983_, v___y_5984_, v___y_5985_, v___y_5986_, v___y_5987_);
lean_dec(v___y_5987_);
lean_dec_ref(v___y_5986_);
lean_dec(v___y_5985_);
lean_dec_ref(v___y_5984_);
lean_dec_ref(v_x_5983_);
lean_dec(v_n_5981_);
return v_res_5989_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_arrowDomainsN(lean_object* v_n_5990_, lean_object* v_type_5991_, lean_object* v_a_5992_, lean_object* v_a_5993_, lean_object* v_a_5994_, lean_object* v_a_5995_){
_start:
{
lean_object* v___f_5997_; lean_object* v___x_5998_; uint8_t v___x_5999_; lean_object* v___x_6000_; 
lean_inc(v_n_5990_);
lean_inc_ref(v_type_5991_);
v___f_5997_ = lean_alloc_closure((void*)(l_Lean_Meta_arrowDomainsN___lam__0___boxed), 9, 2);
lean_closure_set(v___f_5997_, 0, v_type_5991_);
lean_closure_set(v___f_5997_, 1, v_n_5990_);
v___x_5998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5998_, 0, v_n_5990_);
v___x_5999_ = 0;
v___x_6000_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_arrowDomainsN_spec__4___redArg(v_type_5991_, v___x_5998_, v___f_5997_, v___x_5999_, v___x_5999_, v_a_5992_, v_a_5993_, v_a_5994_, v_a_5995_);
return v___x_6000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_arrowDomainsN___boxed(lean_object* v_n_6001_, lean_object* v_type_6002_, lean_object* v_a_6003_, lean_object* v_a_6004_, lean_object* v_a_6005_, lean_object* v_a_6006_, lean_object* v_a_6007_){
_start:
{
lean_object* v_res_6008_; 
v_res_6008_ = l_Lean_Meta_arrowDomainsN(v_n_6001_, v_type_6002_, v_a_6003_, v_a_6004_, v_a_6005_, v_a_6006_);
lean_dec(v_a_6006_);
lean_dec_ref(v_a_6005_);
lean_dec(v_a_6004_);
lean_dec_ref(v_a_6003_);
return v_res_6008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferArgumentTypesN(lean_object* v_n_6009_, lean_object* v_e_6010_, lean_object* v_a_6011_, lean_object* v_a_6012_, lean_object* v_a_6013_, lean_object* v_a_6014_){
_start:
{
lean_object* v___x_6016_; 
v___x_6016_ = lean_infer_type(v_e_6010_, v_a_6011_, v_a_6012_, v_a_6013_, v_a_6014_);
if (lean_obj_tag(v___x_6016_) == 0)
{
lean_object* v_a_6017_; lean_object* v___x_6018_; 
v_a_6017_ = lean_ctor_get(v___x_6016_, 0);
lean_inc(v_a_6017_);
lean_dec_ref_known(v___x_6016_, 1);
v___x_6018_ = l_Lean_Meta_arrowDomainsN(v_n_6009_, v_a_6017_, v_a_6011_, v_a_6012_, v_a_6013_, v_a_6014_);
return v___x_6018_;
}
else
{
lean_object* v_a_6019_; lean_object* v___x_6021_; uint8_t v_isShared_6022_; uint8_t v_isSharedCheck_6026_; 
lean_dec(v_n_6009_);
v_a_6019_ = lean_ctor_get(v___x_6016_, 0);
v_isSharedCheck_6026_ = !lean_is_exclusive(v___x_6016_);
if (v_isSharedCheck_6026_ == 0)
{
v___x_6021_ = v___x_6016_;
v_isShared_6022_ = v_isSharedCheck_6026_;
goto v_resetjp_6020_;
}
else
{
lean_inc(v_a_6019_);
lean_dec(v___x_6016_);
v___x_6021_ = lean_box(0);
v_isShared_6022_ = v_isSharedCheck_6026_;
goto v_resetjp_6020_;
}
v_resetjp_6020_:
{
lean_object* v___x_6024_; 
if (v_isShared_6022_ == 0)
{
v___x_6024_ = v___x_6021_;
goto v_reusejp_6023_;
}
else
{
lean_object* v_reuseFailAlloc_6025_; 
v_reuseFailAlloc_6025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6025_, 0, v_a_6019_);
v___x_6024_ = v_reuseFailAlloc_6025_;
goto v_reusejp_6023_;
}
v_reusejp_6023_:
{
return v___x_6024_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_inferArgumentTypesN___boxed(lean_object* v_n_6027_, lean_object* v_e_6028_, lean_object* v_a_6029_, lean_object* v_a_6030_, lean_object* v_a_6031_, lean_object* v_a_6032_, lean_object* v_a_6033_){
_start:
{
lean_object* v_res_6034_; 
v_res_6034_ = l_Lean_Meta_inferArgumentTypesN(v_n_6027_, v_e_6028_, v_a_6029_, v_a_6030_, v_a_6031_, v_a_6032_);
lean_dec(v_a_6032_);
lean_dec_ref(v_a_6031_);
lean_dec(v_a_6030_);
lean_dec_ref(v_a_6029_);
return v_res_6034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___redArg___lam__0(lean_object* v_x_6035_, lean_object* v___y_6036_, lean_object* v___y_6037_, lean_object* v___y_6038_, lean_object* v___y_6039_){
_start:
{
lean_object* v___x_6088_; uint8_t v_beta_6089_; 
v___x_6088_ = l_Lean_Meta_Context_config(v___y_6036_);
v_beta_6089_ = lean_ctor_get_uint8(v___x_6088_, 13);
if (v_beta_6089_ == 0)
{
lean_dec_ref(v___x_6088_);
goto v___jp_6041_;
}
else
{
uint8_t v_iota_6090_; 
v_iota_6090_ = lean_ctor_get_uint8(v___x_6088_, 12);
if (v_iota_6090_ == 0)
{
lean_dec_ref(v___x_6088_);
goto v___jp_6041_;
}
else
{
uint8_t v_zeta_6091_; 
v_zeta_6091_ = lean_ctor_get_uint8(v___x_6088_, 15);
if (v_zeta_6091_ == 0)
{
lean_dec_ref(v___x_6088_);
goto v___jp_6041_;
}
else
{
uint8_t v_zetaHave_6092_; 
v_zetaHave_6092_ = lean_ctor_get_uint8(v___x_6088_, 18);
if (v_zetaHave_6092_ == 0)
{
lean_dec_ref(v___x_6088_);
goto v___jp_6041_;
}
else
{
uint8_t v_zetaDelta_6093_; 
v_zetaDelta_6093_ = lean_ctor_get_uint8(v___x_6088_, 16);
if (v_zetaDelta_6093_ == 0)
{
lean_dec_ref(v___x_6088_);
goto v___jp_6041_;
}
else
{
uint8_t v_proj_6094_; lean_object* v___x_6095_; lean_object* v___x_6096_; lean_object* v___x_6097_; uint8_t v___x_6098_; 
v_proj_6094_ = lean_ctor_get_uint8(v___x_6088_, 14);
lean_dec_ref(v___x_6088_);
v___x_6095_ = lean_box(v_proj_6094_);
v___x_6096_ = lean_obj_tag_nat(v___x_6095_);
lean_dec(v___x_6095_);
v___x_6097_ = lean_unsigned_to_nat(2u);
v___x_6098_ = lean_nat_dec_eq(v___x_6096_, v___x_6097_);
if (v___x_6098_ == 0)
{
goto v___jp_6041_;
}
else
{
lean_object* v___x_6099_; 
v___x_6099_ = lean_apply_5(v_x_6035_, v___y_6036_, v___y_6037_, v___y_6038_, v___y_6039_, lean_box(0));
return v___x_6099_;
}
}
}
}
}
}
v___jp_6041_:
{
lean_object* v___x_6042_; uint8_t v_foApprox_6043_; uint8_t v_ctxApprox_6044_; uint8_t v_quasiPatternApprox_6045_; uint8_t v_constApprox_6046_; uint8_t v_isDefEqStuckEx_6047_; uint8_t v_unificationHints_6048_; uint8_t v_proofIrrelevance_6049_; uint8_t v_assignSyntheticOpaque_6050_; uint8_t v_offsetCnstrs_6051_; uint8_t v_transparency_6052_; uint8_t v_etaStruct_6053_; uint8_t v_univApprox_6054_; uint8_t v_zetaUnused_6055_; uint8_t v_canUnfoldPredicateConfig_6056_; uint8_t v_stringLitToCtor_6057_; lean_object* v___x_6059_; uint8_t v_isShared_6060_; uint8_t v_isSharedCheck_6087_; 
v___x_6042_ = l_Lean_Meta_Context_config(v___y_6036_);
v_foApprox_6043_ = lean_ctor_get_uint8(v___x_6042_, 0);
v_ctxApprox_6044_ = lean_ctor_get_uint8(v___x_6042_, 1);
v_quasiPatternApprox_6045_ = lean_ctor_get_uint8(v___x_6042_, 2);
v_constApprox_6046_ = lean_ctor_get_uint8(v___x_6042_, 3);
v_isDefEqStuckEx_6047_ = lean_ctor_get_uint8(v___x_6042_, 4);
v_unificationHints_6048_ = lean_ctor_get_uint8(v___x_6042_, 5);
v_proofIrrelevance_6049_ = lean_ctor_get_uint8(v___x_6042_, 6);
v_assignSyntheticOpaque_6050_ = lean_ctor_get_uint8(v___x_6042_, 7);
v_offsetCnstrs_6051_ = lean_ctor_get_uint8(v___x_6042_, 8);
v_transparency_6052_ = lean_ctor_get_uint8(v___x_6042_, 9);
v_etaStruct_6053_ = lean_ctor_get_uint8(v___x_6042_, 10);
v_univApprox_6054_ = lean_ctor_get_uint8(v___x_6042_, 11);
v_zetaUnused_6055_ = lean_ctor_get_uint8(v___x_6042_, 17);
v_canUnfoldPredicateConfig_6056_ = lean_ctor_get_uint8(v___x_6042_, 19);
v_stringLitToCtor_6057_ = lean_ctor_get_uint8(v___x_6042_, 20);
v_isSharedCheck_6087_ = !lean_is_exclusive(v___x_6042_);
if (v_isSharedCheck_6087_ == 0)
{
v___x_6059_ = v___x_6042_;
v_isShared_6060_ = v_isSharedCheck_6087_;
goto v_resetjp_6058_;
}
else
{
lean_dec(v___x_6042_);
v___x_6059_ = lean_box(0);
v_isShared_6060_ = v_isSharedCheck_6087_;
goto v_resetjp_6058_;
}
v_resetjp_6058_:
{
uint8_t v___x_6061_; uint8_t v___x_6062_; lean_object* v___x_6064_; 
v___x_6061_ = 1;
v___x_6062_ = 2;
if (v_isShared_6060_ == 0)
{
v___x_6064_ = v___x_6059_;
goto v_reusejp_6063_;
}
else
{
lean_object* v_reuseFailAlloc_6086_; 
v_reuseFailAlloc_6086_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 0, v_foApprox_6043_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 1, v_ctxApprox_6044_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 2, v_quasiPatternApprox_6045_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 3, v_constApprox_6046_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 4, v_isDefEqStuckEx_6047_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 5, v_unificationHints_6048_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 6, v_proofIrrelevance_6049_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 7, v_assignSyntheticOpaque_6050_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 8, v_offsetCnstrs_6051_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 9, v_transparency_6052_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 10, v_etaStruct_6053_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 11, v_univApprox_6054_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 17, v_zetaUnused_6055_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 19, v_canUnfoldPredicateConfig_6056_);
lean_ctor_set_uint8(v_reuseFailAlloc_6086_, 20, v_stringLitToCtor_6057_);
v___x_6064_ = v_reuseFailAlloc_6086_;
goto v_reusejp_6063_;
}
v_reusejp_6063_:
{
uint8_t v_trackZetaDelta_6065_; lean_object* v_zetaDeltaSet_6066_; lean_object* v_lctx_6067_; lean_object* v_localInstances_6068_; lean_object* v_defEqCtx_x3f_6069_; lean_object* v_synthPendingDepth_6070_; lean_object* v_customCanUnfoldPredicate_x3f_6071_; uint8_t v_univApprox_6072_; uint8_t v_inTypeClassResolution_6073_; uint8_t v_cacheInferType_6074_; lean_object* v___x_6076_; uint8_t v_isShared_6077_; uint8_t v_isSharedCheck_6084_; 
lean_ctor_set_uint8(v___x_6064_, 12, v___x_6061_);
lean_ctor_set_uint8(v___x_6064_, 13, v___x_6061_);
lean_ctor_set_uint8(v___x_6064_, 14, v___x_6062_);
lean_ctor_set_uint8(v___x_6064_, 15, v___x_6061_);
lean_ctor_set_uint8(v___x_6064_, 16, v___x_6061_);
lean_ctor_set_uint8(v___x_6064_, 18, v___x_6061_);
v_trackZetaDelta_6065_ = lean_ctor_get_uint8(v___y_6036_, sizeof(void*)*7);
v_zetaDeltaSet_6066_ = lean_ctor_get(v___y_6036_, 1);
v_lctx_6067_ = lean_ctor_get(v___y_6036_, 2);
v_localInstances_6068_ = lean_ctor_get(v___y_6036_, 3);
v_defEqCtx_x3f_6069_ = lean_ctor_get(v___y_6036_, 4);
v_synthPendingDepth_6070_ = lean_ctor_get(v___y_6036_, 5);
v_customCanUnfoldPredicate_x3f_6071_ = lean_ctor_get(v___y_6036_, 6);
v_univApprox_6072_ = lean_ctor_get_uint8(v___y_6036_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6073_ = lean_ctor_get_uint8(v___y_6036_, sizeof(void*)*7 + 2);
v_cacheInferType_6074_ = lean_ctor_get_uint8(v___y_6036_, sizeof(void*)*7 + 3);
v_isSharedCheck_6084_ = !lean_is_exclusive(v___y_6036_);
if (v_isSharedCheck_6084_ == 0)
{
lean_object* v_unused_6085_; 
v_unused_6085_ = lean_ctor_get(v___y_6036_, 0);
lean_dec(v_unused_6085_);
v___x_6076_ = v___y_6036_;
v_isShared_6077_ = v_isSharedCheck_6084_;
goto v_resetjp_6075_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_6071_);
lean_inc(v_synthPendingDepth_6070_);
lean_inc(v_defEqCtx_x3f_6069_);
lean_inc(v_localInstances_6068_);
lean_inc(v_lctx_6067_);
lean_inc(v_zetaDeltaSet_6066_);
lean_dec(v___y_6036_);
v___x_6076_ = lean_box(0);
v_isShared_6077_ = v_isSharedCheck_6084_;
goto v_resetjp_6075_;
}
v_resetjp_6075_:
{
uint64_t v___x_6078_; lean_object* v___x_6079_; lean_object* v___x_6081_; 
v___x_6078_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_6064_);
v___x_6079_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_6079_, 0, v___x_6064_);
lean_ctor_set_uint64(v___x_6079_, sizeof(void*)*1, v___x_6078_);
if (v_isShared_6077_ == 0)
{
lean_ctor_set(v___x_6076_, 0, v___x_6079_);
v___x_6081_ = v___x_6076_;
goto v_reusejp_6080_;
}
else
{
lean_object* v_reuseFailAlloc_6083_; 
v_reuseFailAlloc_6083_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_6083_, 0, v___x_6079_);
lean_ctor_set(v_reuseFailAlloc_6083_, 1, v_zetaDeltaSet_6066_);
lean_ctor_set(v_reuseFailAlloc_6083_, 2, v_lctx_6067_);
lean_ctor_set(v_reuseFailAlloc_6083_, 3, v_localInstances_6068_);
lean_ctor_set(v_reuseFailAlloc_6083_, 4, v_defEqCtx_x3f_6069_);
lean_ctor_set(v_reuseFailAlloc_6083_, 5, v_synthPendingDepth_6070_);
lean_ctor_set(v_reuseFailAlloc_6083_, 6, v_customCanUnfoldPredicate_x3f_6071_);
lean_ctor_set_uint8(v_reuseFailAlloc_6083_, sizeof(void*)*7, v_trackZetaDelta_6065_);
lean_ctor_set_uint8(v_reuseFailAlloc_6083_, sizeof(void*)*7 + 1, v_univApprox_6072_);
lean_ctor_set_uint8(v_reuseFailAlloc_6083_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6073_);
lean_ctor_set_uint8(v_reuseFailAlloc_6083_, sizeof(void*)*7 + 3, v_cacheInferType_6074_);
v___x_6081_ = v_reuseFailAlloc_6083_;
goto v_reusejp_6080_;
}
v_reusejp_6080_:
{
lean_object* v___x_6082_; 
v___x_6082_ = lean_apply_5(v_x_6035_, v___x_6081_, v___y_6037_, v___y_6038_, v___y_6039_, lean_box(0));
return v___x_6082_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___redArg___lam__0___boxed(lean_object* v_x_6100_, lean_object* v___y_6101_, lean_object* v___y_6102_, lean_object* v___y_6103_, lean_object* v___y_6104_, lean_object* v___y_6105_){
_start:
{
lean_object* v_res_6106_; 
v_res_6106_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6100_, v___y_6101_, v___y_6102_, v___y_6103_, v___y_6104_);
return v_res_6106_;
}
}
static lean_object* _init_l_Lean_Meta_withImplicitConfig___redArg___closed__4(void){
_start:
{
lean_object* v___x_6111_; lean_object* v___x_6112_; lean_object* v___x_6113_; 
v___x_6111_ = l_Lean_Core_instMonadTraceCoreM;
v___x_6112_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__3));
v___x_6113_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___x_6112_, v___x_6111_);
return v___x_6113_;
}
}
static lean_object* _init_l_Lean_Meta_withImplicitConfig___redArg___closed__5(void){
_start:
{
lean_object* v___x_6114_; lean_object* v___f_6115_; lean_object* v___x_6116_; 
v___x_6114_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__4, &l_Lean_Meta_withImplicitConfig___redArg___closed__4_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__4);
v___f_6115_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__2));
v___x_6116_ = l_Lean_instMonadTraceOfMonadLift___redArg(v___f_6115_, v___x_6114_);
return v___x_6116_;
}
}
static lean_object* _init_l_Lean_Meta_withImplicitConfig___redArg___closed__8(void){
_start:
{
lean_object* v___x_6119_; lean_object* v___x_6120_; lean_object* v___x_6121_; lean_object* v___x_6122_; 
v___x_6119_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_6120_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__3));
v___x_6121_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__7));
v___x_6122_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_6121_, v___x_6120_, v___x_6119_);
return v___x_6122_;
}
}
static lean_object* _init_l_Lean_Meta_withImplicitConfig___redArg___closed__9(void){
_start:
{
lean_object* v___x_6123_; lean_object* v___f_6124_; lean_object* v___f_6125_; lean_object* v___x_6126_; 
v___x_6123_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__8, &l_Lean_Meta_withImplicitConfig___redArg___closed__8_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__8);
v___f_6124_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__2));
v___f_6125_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__6));
v___x_6126_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_6125_, v___f_6124_, v___x_6123_);
return v___x_6126_;
}
}
static lean_object* _init_l_Lean_Meta_withImplicitConfig___redArg___closed__16(void){
_start:
{
lean_object* v___x_6137_; lean_object* v___x_6138_; lean_object* v___x_6139_; 
v___x_6137_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__13));
v___x_6138_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__15));
v___x_6139_ = l_Lean_Name_append(v___x_6138_, v___x_6137_);
return v___x_6139_;
}
}
static lean_object* _init_l_Lean_Meta_withImplicitConfig___redArg___closed__18(void){
_start:
{
lean_object* v___x_6141_; lean_object* v___x_6142_; 
v___x_6141_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__17));
v___x_6142_ = l_Lean_stringToMessageData(v___x_6141_);
return v___x_6142_;
}
}
static lean_object* _init_l_Lean_Meta_withImplicitConfig___redArg___closed__20(void){
_start:
{
lean_object* v___x_6144_; lean_object* v___x_6145_; 
v___x_6144_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__19));
v___x_6145_ = l_Lean_stringToMessageData(v___x_6144_);
return v___x_6145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___redArg(lean_object* v_x_6146_, lean_object* v_a_6147_, lean_object* v_a_6148_, lean_object* v_a_6149_, lean_object* v_a_6150_){
_start:
{
lean_object* v___y_6153_; lean_object* v___x_6170_; lean_object* v_toApplicative_6171_; lean_object* v_toFunctor_6172_; lean_object* v_toSeq_6173_; lean_object* v_toSeqLeft_6174_; lean_object* v_toSeqRight_6175_; lean_object* v___f_6176_; lean_object* v___f_6177_; lean_object* v___f_6178_; lean_object* v___f_6179_; lean_object* v___x_6180_; lean_object* v___f_6181_; lean_object* v___f_6182_; lean_object* v___f_6183_; lean_object* v___x_6184_; lean_object* v___x_6185_; lean_object* v___x_6186_; lean_object* v_toApplicative_6187_; lean_object* v___x_6189_; uint8_t v_isShared_6190_; uint8_t v_isSharedCheck_6269_; 
v___x_6170_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1);
v_toApplicative_6171_ = lean_ctor_get(v___x_6170_, 0);
v_toFunctor_6172_ = lean_ctor_get(v_toApplicative_6171_, 0);
v_toSeq_6173_ = lean_ctor_get(v_toApplicative_6171_, 2);
v_toSeqLeft_6174_ = lean_ctor_get(v_toApplicative_6171_, 3);
v_toSeqRight_6175_ = lean_ctor_get(v_toApplicative_6171_, 4);
v___f_6176_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__2));
v___f_6177_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__3));
lean_inc_ref_n(v_toFunctor_6172_, 2);
v___f_6178_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_6178_, 0, v_toFunctor_6172_);
v___f_6179_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6179_, 0, v_toFunctor_6172_);
v___x_6180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6180_, 0, v___f_6178_);
lean_ctor_set(v___x_6180_, 1, v___f_6179_);
lean_inc(v_toSeqRight_6175_);
v___f_6181_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6181_, 0, v_toSeqRight_6175_);
lean_inc(v_toSeqLeft_6174_);
v___f_6182_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_6182_, 0, v_toSeqLeft_6174_);
lean_inc(v_toSeq_6173_);
v___f_6183_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_6183_, 0, v_toSeq_6173_);
v___x_6184_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_6184_, 0, v___x_6180_);
lean_ctor_set(v___x_6184_, 1, v___f_6176_);
lean_ctor_set(v___x_6184_, 2, v___f_6183_);
lean_ctor_set(v___x_6184_, 3, v___f_6182_);
lean_ctor_set(v___x_6184_, 4, v___f_6181_);
v___x_6185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6185_, 0, v___x_6184_);
lean_ctor_set(v___x_6185_, 1, v___f_6177_);
v___x_6186_ = l_StateRefT_x27_instMonad___redArg(v___x_6185_);
v_toApplicative_6187_ = lean_ctor_get(v___x_6186_, 0);
v_isSharedCheck_6269_ = !lean_is_exclusive(v___x_6186_);
if (v_isSharedCheck_6269_ == 0)
{
lean_object* v_unused_6270_; 
v_unused_6270_ = lean_ctor_get(v___x_6186_, 1);
lean_dec(v_unused_6270_);
v___x_6189_ = v___x_6186_;
v_isShared_6190_ = v_isSharedCheck_6269_;
goto v_resetjp_6188_;
}
else
{
lean_inc(v_toApplicative_6187_);
lean_dec(v___x_6186_);
v___x_6189_ = lean_box(0);
v_isShared_6190_ = v_isSharedCheck_6269_;
goto v_resetjp_6188_;
}
v___jp_6152_:
{
if (lean_obj_tag(v___y_6153_) == 0)
{
lean_object* v_a_6154_; lean_object* v___x_6156_; uint8_t v_isShared_6157_; uint8_t v_isSharedCheck_6161_; 
v_a_6154_ = lean_ctor_get(v___y_6153_, 0);
v_isSharedCheck_6161_ = !lean_is_exclusive(v___y_6153_);
if (v_isSharedCheck_6161_ == 0)
{
v___x_6156_ = v___y_6153_;
v_isShared_6157_ = v_isSharedCheck_6161_;
goto v_resetjp_6155_;
}
else
{
lean_inc(v_a_6154_);
lean_dec(v___y_6153_);
v___x_6156_ = lean_box(0);
v_isShared_6157_ = v_isSharedCheck_6161_;
goto v_resetjp_6155_;
}
v_resetjp_6155_:
{
lean_object* v___x_6159_; 
if (v_isShared_6157_ == 0)
{
v___x_6159_ = v___x_6156_;
goto v_reusejp_6158_;
}
else
{
lean_object* v_reuseFailAlloc_6160_; 
v_reuseFailAlloc_6160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6160_, 0, v_a_6154_);
v___x_6159_ = v_reuseFailAlloc_6160_;
goto v_reusejp_6158_;
}
v_reusejp_6158_:
{
return v___x_6159_;
}
}
}
else
{
lean_object* v_a_6162_; lean_object* v___x_6164_; uint8_t v_isShared_6165_; uint8_t v_isSharedCheck_6169_; 
v_a_6162_ = lean_ctor_get(v___y_6153_, 0);
v_isSharedCheck_6169_ = !lean_is_exclusive(v___y_6153_);
if (v_isSharedCheck_6169_ == 0)
{
v___x_6164_ = v___y_6153_;
v_isShared_6165_ = v_isSharedCheck_6169_;
goto v_resetjp_6163_;
}
else
{
lean_inc(v_a_6162_);
lean_dec(v___y_6153_);
v___x_6164_ = lean_box(0);
v_isShared_6165_ = v_isSharedCheck_6169_;
goto v_resetjp_6163_;
}
v_resetjp_6163_:
{
lean_object* v___x_6167_; 
if (v_isShared_6165_ == 0)
{
v___x_6167_ = v___x_6164_;
goto v_reusejp_6166_;
}
else
{
lean_object* v_reuseFailAlloc_6168_; 
v_reuseFailAlloc_6168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6168_, 0, v_a_6162_);
v___x_6167_ = v_reuseFailAlloc_6168_;
goto v_reusejp_6166_;
}
v_reusejp_6166_:
{
return v___x_6167_;
}
}
}
}
v_resetjp_6188_:
{
lean_object* v_toFunctor_6191_; lean_object* v_toSeq_6192_; lean_object* v_toSeqLeft_6193_; lean_object* v_toSeqRight_6194_; lean_object* v___x_6196_; uint8_t v_isShared_6197_; uint8_t v_isSharedCheck_6267_; 
v_toFunctor_6191_ = lean_ctor_get(v_toApplicative_6187_, 0);
v_toSeq_6192_ = lean_ctor_get(v_toApplicative_6187_, 2);
v_toSeqLeft_6193_ = lean_ctor_get(v_toApplicative_6187_, 3);
v_toSeqRight_6194_ = lean_ctor_get(v_toApplicative_6187_, 4);
v_isSharedCheck_6267_ = !lean_is_exclusive(v_toApplicative_6187_);
if (v_isSharedCheck_6267_ == 0)
{
lean_object* v_unused_6268_; 
v_unused_6268_ = lean_ctor_get(v_toApplicative_6187_, 1);
lean_dec(v_unused_6268_);
v___x_6196_ = v_toApplicative_6187_;
v_isShared_6197_ = v_isSharedCheck_6267_;
goto v_resetjp_6195_;
}
else
{
lean_inc(v_toSeqRight_6194_);
lean_inc(v_toSeqLeft_6193_);
lean_inc(v_toSeq_6192_);
lean_inc(v_toFunctor_6191_);
lean_dec(v_toApplicative_6187_);
v___x_6196_ = lean_box(0);
v_isShared_6197_ = v_isSharedCheck_6267_;
goto v_resetjp_6195_;
}
v_resetjp_6195_:
{
lean_object* v___f_6198_; lean_object* v___f_6199_; lean_object* v___f_6200_; lean_object* v___f_6201_; lean_object* v___x_6202_; lean_object* v___f_6203_; lean_object* v___f_6204_; lean_object* v___f_6205_; lean_object* v___x_6207_; 
v___f_6198_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__0));
v___f_6199_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__1));
lean_inc_ref(v_toFunctor_6191_);
v___f_6200_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_6200_, 0, v_toFunctor_6191_);
v___f_6201_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6201_, 0, v_toFunctor_6191_);
v___x_6202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6202_, 0, v___f_6200_);
lean_ctor_set(v___x_6202_, 1, v___f_6201_);
v___f_6203_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6203_, 0, v_toSeqRight_6194_);
v___f_6204_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_6204_, 0, v_toSeqLeft_6193_);
v___f_6205_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_6205_, 0, v_toSeq_6192_);
if (v_isShared_6197_ == 0)
{
lean_ctor_set(v___x_6196_, 4, v___f_6203_);
lean_ctor_set(v___x_6196_, 3, v___f_6204_);
lean_ctor_set(v___x_6196_, 2, v___f_6205_);
lean_ctor_set(v___x_6196_, 1, v___f_6198_);
lean_ctor_set(v___x_6196_, 0, v___x_6202_);
v___x_6207_ = v___x_6196_;
goto v_reusejp_6206_;
}
else
{
lean_object* v_reuseFailAlloc_6266_; 
v_reuseFailAlloc_6266_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6266_, 0, v___x_6202_);
lean_ctor_set(v_reuseFailAlloc_6266_, 1, v___f_6198_);
lean_ctor_set(v_reuseFailAlloc_6266_, 2, v___f_6205_);
lean_ctor_set(v_reuseFailAlloc_6266_, 3, v___f_6204_);
lean_ctor_set(v_reuseFailAlloc_6266_, 4, v___f_6203_);
v___x_6207_ = v_reuseFailAlloc_6266_;
goto v_reusejp_6206_;
}
v_reusejp_6206_:
{
lean_object* v___x_6209_; 
if (v_isShared_6190_ == 0)
{
lean_ctor_set(v___x_6189_, 1, v___f_6199_);
lean_ctor_set(v___x_6189_, 0, v___x_6207_);
v___x_6209_ = v___x_6189_;
goto v_reusejp_6208_;
}
else
{
lean_object* v_reuseFailAlloc_6265_; 
v_reuseFailAlloc_6265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6265_, 0, v___x_6207_);
lean_ctor_set(v_reuseFailAlloc_6265_, 1, v___f_6199_);
v___x_6209_ = v_reuseFailAlloc_6265_;
goto v_reusejp_6208_;
}
v_reusejp_6208_:
{
lean_object* v___x_6210_; lean_object* v___x_6211_; lean_object* v_toMonadRef_6212_; lean_object* v___x_6213_; uint8_t v_transparency_6214_; lean_object* v___y_6216_; lean_object* v___y_6217_; lean_object* v___y_6218_; lean_object* v___y_6219_; uint8_t v___x_6239_; uint8_t v___x_6240_; 
v___x_6210_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__5, &l_Lean_Meta_withImplicitConfig___redArg___closed__5_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__5);
v___x_6211_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__9, &l_Lean_Meta_withImplicitConfig___redArg___closed__9_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__9);
v_toMonadRef_6212_ = lean_ctor_get(v___x_6211_, 0);
v___x_6213_ = l_Lean_Meta_Context_config(v_a_6147_);
v_transparency_6214_ = lean_ctor_get_uint8(v___x_6213_, 9);
lean_dec_ref(v___x_6213_);
v___x_6239_ = 5;
v___x_6240_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_6214_, v___x_6239_);
if (v___x_6240_ == 0)
{
lean_dec_ref(v___x_6209_);
v___y_6216_ = v_a_6147_;
v___y_6217_ = v_a_6148_;
v___y_6218_ = v_a_6149_;
v___y_6219_ = v_a_6150_;
goto v___jp_6215_;
}
else
{
lean_object* v_toCold_6241_; lean_object* v_options_6242_; uint8_t v_hasTrace_6243_; 
v_toCold_6241_ = lean_ctor_get(v_a_6149_, 0);
v_options_6242_ = lean_ctor_get(v_toCold_6241_, 2);
v_hasTrace_6243_ = lean_ctor_get_uint8(v_options_6242_, sizeof(void*)*1);
if (v_hasTrace_6243_ == 0)
{
lean_dec_ref(v___x_6209_);
v___y_6216_ = v_a_6147_;
v___y_6217_ = v_a_6148_;
v___y_6218_ = v_a_6149_;
v___y_6219_ = v_a_6150_;
goto v___jp_6215_;
}
else
{
lean_object* v_inheritedTraceOptions_6244_; lean_object* v___x_6245_; lean_object* v___x_6246_; uint8_t v___x_6247_; 
v_inheritedTraceOptions_6244_ = lean_ctor_get(v_toCold_6241_, 11);
v___x_6245_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__13));
v___x_6246_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__16, &l_Lean_Meta_withImplicitConfig___redArg___closed__16_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__16);
v___x_6247_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6244_, v_options_6242_, v___x_6246_);
if (v___x_6247_ == 0)
{
lean_dec_ref(v___x_6209_);
v___y_6216_ = v_a_6147_;
v___y_6217_ = v_a_6148_;
v___y_6218_ = v_a_6149_;
v___y_6219_ = v_a_6150_;
goto v___jp_6215_;
}
else
{
lean_object* v___x_6248_; lean_object* v___x_6249_; lean_object* v___x_6250_; lean_object* v___x_6251_; lean_object* v___x_6252_; lean_object* v___x_6253_; lean_object* v___x_6254_; lean_object* v___x_1877__overap_6255_; lean_object* v___x_6256_; 
v___x_6248_ = l_Lean_Meta_instAddMessageContextMetaM;
v___x_6249_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__18, &l_Lean_Meta_withImplicitConfig___redArg___closed__18_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__18);
v___x_6250_ = l_Lean_Meta_TransparencyMode_toString(v_transparency_6214_);
v___x_6251_ = l_Lean_stringToMessageData(v___x_6250_);
v___x_6252_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6252_, 0, v___x_6249_);
lean_ctor_set(v___x_6252_, 1, v___x_6251_);
v___x_6253_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__20, &l_Lean_Meta_withImplicitConfig___redArg___closed__20_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__20);
v___x_6254_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6254_, 0, v___x_6252_);
lean_ctor_set(v___x_6254_, 1, v___x_6253_);
lean_inc_ref(v_toMonadRef_6212_);
v___x_1877__overap_6255_ = l_Lean_addTrace___redArg(v___x_6209_, v___x_6210_, v_toMonadRef_6212_, v___x_6248_, v___x_6245_, v___x_6254_);
lean_inc(v_a_6150_);
lean_inc_ref(v_a_6149_);
lean_inc(v_a_6148_);
lean_inc_ref(v_a_6147_);
v___x_6256_ = lean_apply_5(v___x_1877__overap_6255_, v_a_6147_, v_a_6148_, v_a_6149_, v_a_6150_, lean_box(0));
if (lean_obj_tag(v___x_6256_) == 0)
{
lean_dec_ref_known(v___x_6256_, 1);
v___y_6216_ = v_a_6147_;
v___y_6217_ = v_a_6148_;
v___y_6218_ = v_a_6149_;
v___y_6219_ = v_a_6150_;
goto v___jp_6215_;
}
else
{
lean_object* v_a_6257_; lean_object* v___x_6259_; uint8_t v_isShared_6260_; uint8_t v_isSharedCheck_6264_; 
lean_dec_ref(v_x_6146_);
v_a_6257_ = lean_ctor_get(v___x_6256_, 0);
v_isSharedCheck_6264_ = !lean_is_exclusive(v___x_6256_);
if (v_isSharedCheck_6264_ == 0)
{
v___x_6259_ = v___x_6256_;
v_isShared_6260_ = v_isSharedCheck_6264_;
goto v_resetjp_6258_;
}
else
{
lean_inc(v_a_6257_);
lean_dec(v___x_6256_);
v___x_6259_ = lean_box(0);
v_isShared_6260_ = v_isSharedCheck_6264_;
goto v_resetjp_6258_;
}
v_resetjp_6258_:
{
lean_object* v___x_6262_; 
if (v_isShared_6260_ == 0)
{
v___x_6262_ = v___x_6259_;
goto v_reusejp_6261_;
}
else
{
lean_object* v_reuseFailAlloc_6263_; 
v_reuseFailAlloc_6263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6263_, 0, v_a_6257_);
v___x_6262_ = v_reuseFailAlloc_6263_;
goto v_reusejp_6261_;
}
v_reusejp_6261_:
{
return v___x_6262_;
}
}
}
}
}
}
v___jp_6215_:
{
lean_object* v___x_6220_; uint8_t v_transparency_6221_; uint8_t v___x_6222_; uint8_t v___x_6223_; 
v___x_6220_ = l_Lean_Meta_Context_config(v___y_6216_);
v_transparency_6221_ = lean_ctor_get_uint8(v___x_6220_, 9);
lean_dec_ref(v___x_6220_);
v___x_6222_ = 5;
v___x_6223_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_6221_, v___x_6222_);
if (v___x_6223_ == 0)
{
lean_object* v___x_6224_; 
lean_inc(v___y_6219_);
lean_inc_ref(v___y_6218_);
lean_inc(v___y_6217_);
lean_inc_ref(v___y_6216_);
v___x_6224_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6146_, v___y_6216_, v___y_6217_, v___y_6218_, v___y_6219_);
v___y_6153_ = v___x_6224_;
goto v___jp_6152_;
}
else
{
lean_object* v_keyedConfig_6225_; uint8_t v_trackZetaDelta_6226_; lean_object* v_zetaDeltaSet_6227_; lean_object* v_lctx_6228_; lean_object* v_localInstances_6229_; lean_object* v_defEqCtx_x3f_6230_; lean_object* v_synthPendingDepth_6231_; lean_object* v_customCanUnfoldPredicate_x3f_6232_; uint8_t v_univApprox_6233_; uint8_t v_inTypeClassResolution_6234_; uint8_t v_cacheInferType_6235_; lean_object* v___x_6236_; lean_object* v___x_6237_; lean_object* v___x_6238_; 
v_keyedConfig_6225_ = lean_ctor_get(v___y_6216_, 0);
v_trackZetaDelta_6226_ = lean_ctor_get_uint8(v___y_6216_, sizeof(void*)*7);
v_zetaDeltaSet_6227_ = lean_ctor_get(v___y_6216_, 1);
v_lctx_6228_ = lean_ctor_get(v___y_6216_, 2);
v_localInstances_6229_ = lean_ctor_get(v___y_6216_, 3);
v_defEqCtx_x3f_6230_ = lean_ctor_get(v___y_6216_, 4);
v_synthPendingDepth_6231_ = lean_ctor_get(v___y_6216_, 5);
v_customCanUnfoldPredicate_x3f_6232_ = lean_ctor_get(v___y_6216_, 6);
v_univApprox_6233_ = lean_ctor_get_uint8(v___y_6216_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6234_ = lean_ctor_get_uint8(v___y_6216_, sizeof(void*)*7 + 2);
v_cacheInferType_6235_ = lean_ctor_get_uint8(v___y_6216_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_6225_);
v___x_6236_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_6222_, v_keyedConfig_6225_);
lean_inc(v_customCanUnfoldPredicate_x3f_6232_);
lean_inc(v_synthPendingDepth_6231_);
lean_inc(v_defEqCtx_x3f_6230_);
lean_inc_ref(v_localInstances_6229_);
lean_inc_ref(v_lctx_6228_);
lean_inc(v_zetaDeltaSet_6227_);
v___x_6237_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6237_, 0, v___x_6236_);
lean_ctor_set(v___x_6237_, 1, v_zetaDeltaSet_6227_);
lean_ctor_set(v___x_6237_, 2, v_lctx_6228_);
lean_ctor_set(v___x_6237_, 3, v_localInstances_6229_);
lean_ctor_set(v___x_6237_, 4, v_defEqCtx_x3f_6230_);
lean_ctor_set(v___x_6237_, 5, v_synthPendingDepth_6231_);
lean_ctor_set(v___x_6237_, 6, v_customCanUnfoldPredicate_x3f_6232_);
lean_ctor_set_uint8(v___x_6237_, sizeof(void*)*7, v_trackZetaDelta_6226_);
lean_ctor_set_uint8(v___x_6237_, sizeof(void*)*7 + 1, v_univApprox_6233_);
lean_ctor_set_uint8(v___x_6237_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6234_);
lean_ctor_set_uint8(v___x_6237_, sizeof(void*)*7 + 3, v_cacheInferType_6235_);
lean_inc(v___y_6219_);
lean_inc_ref(v___y_6218_);
lean_inc(v___y_6217_);
v___x_6238_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6146_, v___x_6237_, v___y_6217_, v___y_6218_, v___y_6219_);
v___y_6153_ = v___x_6238_;
goto v___jp_6152_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___redArg___boxed(lean_object* v_x_6271_, lean_object* v_a_6272_, lean_object* v_a_6273_, lean_object* v_a_6274_, lean_object* v_a_6275_, lean_object* v_a_6276_){
_start:
{
lean_object* v_res_6277_; 
v_res_6277_ = l_Lean_Meta_withImplicitConfig___redArg(v_x_6271_, v_a_6272_, v_a_6273_, v_a_6274_, v_a_6275_);
lean_dec(v_a_6275_);
lean_dec_ref(v_a_6274_);
lean_dec(v_a_6273_);
lean_dec_ref(v_a_6272_);
return v_res_6277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig(lean_object* v_00_u03b1_6278_, lean_object* v_x_6279_, lean_object* v_a_6280_, lean_object* v_a_6281_, lean_object* v_a_6282_, lean_object* v_a_6283_){
_start:
{
lean_object* v___y_6286_; lean_object* v___x_6303_; lean_object* v_toApplicative_6304_; lean_object* v_toFunctor_6305_; lean_object* v_toSeq_6306_; lean_object* v_toSeqLeft_6307_; lean_object* v_toSeqRight_6308_; lean_object* v___f_6309_; lean_object* v___f_6310_; lean_object* v___f_6311_; lean_object* v___f_6312_; lean_object* v___x_6313_; lean_object* v___f_6314_; lean_object* v___f_6315_; lean_object* v___f_6316_; lean_object* v___x_6317_; lean_object* v___x_6318_; lean_object* v___x_6319_; lean_object* v_toApplicative_6320_; lean_object* v___x_6322_; uint8_t v_isShared_6323_; uint8_t v_isSharedCheck_6402_; 
v___x_6303_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1);
v_toApplicative_6304_ = lean_ctor_get(v___x_6303_, 0);
v_toFunctor_6305_ = lean_ctor_get(v_toApplicative_6304_, 0);
v_toSeq_6306_ = lean_ctor_get(v_toApplicative_6304_, 2);
v_toSeqLeft_6307_ = lean_ctor_get(v_toApplicative_6304_, 3);
v_toSeqRight_6308_ = lean_ctor_get(v_toApplicative_6304_, 4);
v___f_6309_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__2));
v___f_6310_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__3));
lean_inc_ref_n(v_toFunctor_6305_, 2);
v___f_6311_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_6311_, 0, v_toFunctor_6305_);
v___f_6312_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6312_, 0, v_toFunctor_6305_);
v___x_6313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6313_, 0, v___f_6311_);
lean_ctor_set(v___x_6313_, 1, v___f_6312_);
lean_inc(v_toSeqRight_6308_);
v___f_6314_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6314_, 0, v_toSeqRight_6308_);
lean_inc(v_toSeqLeft_6307_);
v___f_6315_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_6315_, 0, v_toSeqLeft_6307_);
lean_inc(v_toSeq_6306_);
v___f_6316_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_6316_, 0, v_toSeq_6306_);
v___x_6317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_6317_, 0, v___x_6313_);
lean_ctor_set(v___x_6317_, 1, v___f_6309_);
lean_ctor_set(v___x_6317_, 2, v___f_6316_);
lean_ctor_set(v___x_6317_, 3, v___f_6315_);
lean_ctor_set(v___x_6317_, 4, v___f_6314_);
v___x_6318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6318_, 0, v___x_6317_);
lean_ctor_set(v___x_6318_, 1, v___f_6310_);
v___x_6319_ = l_StateRefT_x27_instMonad___redArg(v___x_6318_);
v_toApplicative_6320_ = lean_ctor_get(v___x_6319_, 0);
v_isSharedCheck_6402_ = !lean_is_exclusive(v___x_6319_);
if (v_isSharedCheck_6402_ == 0)
{
lean_object* v_unused_6403_; 
v_unused_6403_ = lean_ctor_get(v___x_6319_, 1);
lean_dec(v_unused_6403_);
v___x_6322_ = v___x_6319_;
v_isShared_6323_ = v_isSharedCheck_6402_;
goto v_resetjp_6321_;
}
else
{
lean_inc(v_toApplicative_6320_);
lean_dec(v___x_6319_);
v___x_6322_ = lean_box(0);
v_isShared_6323_ = v_isSharedCheck_6402_;
goto v_resetjp_6321_;
}
v___jp_6285_:
{
if (lean_obj_tag(v___y_6286_) == 0)
{
lean_object* v_a_6287_; lean_object* v___x_6289_; uint8_t v_isShared_6290_; uint8_t v_isSharedCheck_6294_; 
v_a_6287_ = lean_ctor_get(v___y_6286_, 0);
v_isSharedCheck_6294_ = !lean_is_exclusive(v___y_6286_);
if (v_isSharedCheck_6294_ == 0)
{
v___x_6289_ = v___y_6286_;
v_isShared_6290_ = v_isSharedCheck_6294_;
goto v_resetjp_6288_;
}
else
{
lean_inc(v_a_6287_);
lean_dec(v___y_6286_);
v___x_6289_ = lean_box(0);
v_isShared_6290_ = v_isSharedCheck_6294_;
goto v_resetjp_6288_;
}
v_resetjp_6288_:
{
lean_object* v___x_6292_; 
if (v_isShared_6290_ == 0)
{
v___x_6292_ = v___x_6289_;
goto v_reusejp_6291_;
}
else
{
lean_object* v_reuseFailAlloc_6293_; 
v_reuseFailAlloc_6293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6293_, 0, v_a_6287_);
v___x_6292_ = v_reuseFailAlloc_6293_;
goto v_reusejp_6291_;
}
v_reusejp_6291_:
{
return v___x_6292_;
}
}
}
else
{
lean_object* v_a_6295_; lean_object* v___x_6297_; uint8_t v_isShared_6298_; uint8_t v_isSharedCheck_6302_; 
v_a_6295_ = lean_ctor_get(v___y_6286_, 0);
v_isSharedCheck_6302_ = !lean_is_exclusive(v___y_6286_);
if (v_isSharedCheck_6302_ == 0)
{
v___x_6297_ = v___y_6286_;
v_isShared_6298_ = v_isSharedCheck_6302_;
goto v_resetjp_6296_;
}
else
{
lean_inc(v_a_6295_);
lean_dec(v___y_6286_);
v___x_6297_ = lean_box(0);
v_isShared_6298_ = v_isSharedCheck_6302_;
goto v_resetjp_6296_;
}
v_resetjp_6296_:
{
lean_object* v___x_6300_; 
if (v_isShared_6298_ == 0)
{
v___x_6300_ = v___x_6297_;
goto v_reusejp_6299_;
}
else
{
lean_object* v_reuseFailAlloc_6301_; 
v_reuseFailAlloc_6301_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6301_, 0, v_a_6295_);
v___x_6300_ = v_reuseFailAlloc_6301_;
goto v_reusejp_6299_;
}
v_reusejp_6299_:
{
return v___x_6300_;
}
}
}
}
v_resetjp_6321_:
{
lean_object* v_toFunctor_6324_; lean_object* v_toSeq_6325_; lean_object* v_toSeqLeft_6326_; lean_object* v_toSeqRight_6327_; lean_object* v___x_6329_; uint8_t v_isShared_6330_; uint8_t v_isSharedCheck_6400_; 
v_toFunctor_6324_ = lean_ctor_get(v_toApplicative_6320_, 0);
v_toSeq_6325_ = lean_ctor_get(v_toApplicative_6320_, 2);
v_toSeqLeft_6326_ = lean_ctor_get(v_toApplicative_6320_, 3);
v_toSeqRight_6327_ = lean_ctor_get(v_toApplicative_6320_, 4);
v_isSharedCheck_6400_ = !lean_is_exclusive(v_toApplicative_6320_);
if (v_isSharedCheck_6400_ == 0)
{
lean_object* v_unused_6401_; 
v_unused_6401_ = lean_ctor_get(v_toApplicative_6320_, 1);
lean_dec(v_unused_6401_);
v___x_6329_ = v_toApplicative_6320_;
v_isShared_6330_ = v_isSharedCheck_6400_;
goto v_resetjp_6328_;
}
else
{
lean_inc(v_toSeqRight_6327_);
lean_inc(v_toSeqLeft_6326_);
lean_inc(v_toSeq_6325_);
lean_inc(v_toFunctor_6324_);
lean_dec(v_toApplicative_6320_);
v___x_6329_ = lean_box(0);
v_isShared_6330_ = v_isSharedCheck_6400_;
goto v_resetjp_6328_;
}
v_resetjp_6328_:
{
lean_object* v___f_6331_; lean_object* v___f_6332_; lean_object* v___f_6333_; lean_object* v___f_6334_; lean_object* v___x_6335_; lean_object* v___f_6336_; lean_object* v___f_6337_; lean_object* v___f_6338_; lean_object* v___x_6340_; 
v___f_6331_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__0));
v___f_6332_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__1));
lean_inc_ref(v_toFunctor_6324_);
v___f_6333_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_6333_, 0, v_toFunctor_6324_);
v___f_6334_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6334_, 0, v_toFunctor_6324_);
v___x_6335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6335_, 0, v___f_6333_);
lean_ctor_set(v___x_6335_, 1, v___f_6334_);
v___f_6336_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_6336_, 0, v_toSeqRight_6327_);
v___f_6337_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_6337_, 0, v_toSeqLeft_6326_);
v___f_6338_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_6338_, 0, v_toSeq_6325_);
if (v_isShared_6330_ == 0)
{
lean_ctor_set(v___x_6329_, 4, v___f_6336_);
lean_ctor_set(v___x_6329_, 3, v___f_6337_);
lean_ctor_set(v___x_6329_, 2, v___f_6338_);
lean_ctor_set(v___x_6329_, 1, v___f_6331_);
lean_ctor_set(v___x_6329_, 0, v___x_6335_);
v___x_6340_ = v___x_6329_;
goto v_reusejp_6339_;
}
else
{
lean_object* v_reuseFailAlloc_6399_; 
v_reuseFailAlloc_6399_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_6399_, 0, v___x_6335_);
lean_ctor_set(v_reuseFailAlloc_6399_, 1, v___f_6331_);
lean_ctor_set(v_reuseFailAlloc_6399_, 2, v___f_6338_);
lean_ctor_set(v_reuseFailAlloc_6399_, 3, v___f_6337_);
lean_ctor_set(v_reuseFailAlloc_6399_, 4, v___f_6336_);
v___x_6340_ = v_reuseFailAlloc_6399_;
goto v_reusejp_6339_;
}
v_reusejp_6339_:
{
lean_object* v___x_6342_; 
if (v_isShared_6323_ == 0)
{
lean_ctor_set(v___x_6322_, 1, v___f_6332_);
lean_ctor_set(v___x_6322_, 0, v___x_6340_);
v___x_6342_ = v___x_6322_;
goto v_reusejp_6341_;
}
else
{
lean_object* v_reuseFailAlloc_6398_; 
v_reuseFailAlloc_6398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6398_, 0, v___x_6340_);
lean_ctor_set(v_reuseFailAlloc_6398_, 1, v___f_6332_);
v___x_6342_ = v_reuseFailAlloc_6398_;
goto v_reusejp_6341_;
}
v_reusejp_6341_:
{
lean_object* v___x_6343_; lean_object* v___x_6344_; lean_object* v_toMonadRef_6345_; lean_object* v___x_6346_; uint8_t v_transparency_6347_; lean_object* v___y_6349_; lean_object* v___y_6350_; lean_object* v___y_6351_; lean_object* v___y_6352_; uint8_t v___x_6372_; uint8_t v___x_6373_; 
v___x_6343_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__5, &l_Lean_Meta_withImplicitConfig___redArg___closed__5_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__5);
v___x_6344_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__9, &l_Lean_Meta_withImplicitConfig___redArg___closed__9_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__9);
v_toMonadRef_6345_ = lean_ctor_get(v___x_6344_, 0);
v___x_6346_ = l_Lean_Meta_Context_config(v_a_6280_);
v_transparency_6347_ = lean_ctor_get_uint8(v___x_6346_, 9);
lean_dec_ref(v___x_6346_);
v___x_6372_ = 5;
v___x_6373_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_6347_, v___x_6372_);
if (v___x_6373_ == 0)
{
lean_dec_ref(v___x_6342_);
v___y_6349_ = v_a_6280_;
v___y_6350_ = v_a_6281_;
v___y_6351_ = v_a_6282_;
v___y_6352_ = v_a_6283_;
goto v___jp_6348_;
}
else
{
lean_object* v_toCold_6374_; lean_object* v_options_6375_; uint8_t v_hasTrace_6376_; 
v_toCold_6374_ = lean_ctor_get(v_a_6282_, 0);
v_options_6375_ = lean_ctor_get(v_toCold_6374_, 2);
v_hasTrace_6376_ = lean_ctor_get_uint8(v_options_6375_, sizeof(void*)*1);
if (v_hasTrace_6376_ == 0)
{
lean_dec_ref(v___x_6342_);
v___y_6349_ = v_a_6280_;
v___y_6350_ = v_a_6281_;
v___y_6351_ = v_a_6282_;
v___y_6352_ = v_a_6283_;
goto v___jp_6348_;
}
else
{
lean_object* v_inheritedTraceOptions_6377_; lean_object* v___x_6378_; lean_object* v___x_6379_; uint8_t v___x_6380_; 
v_inheritedTraceOptions_6377_ = lean_ctor_get(v_toCold_6374_, 11);
v___x_6378_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__13));
v___x_6379_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__16, &l_Lean_Meta_withImplicitConfig___redArg___closed__16_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__16);
v___x_6380_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_6377_, v_options_6375_, v___x_6379_);
if (v___x_6380_ == 0)
{
lean_dec_ref(v___x_6342_);
v___y_6349_ = v_a_6280_;
v___y_6350_ = v_a_6281_;
v___y_6351_ = v_a_6282_;
v___y_6352_ = v_a_6283_;
goto v___jp_6348_;
}
else
{
lean_object* v___x_6381_; lean_object* v___x_6382_; lean_object* v___x_6383_; lean_object* v___x_6384_; lean_object* v___x_6385_; lean_object* v___x_6386_; lean_object* v___x_6387_; lean_object* v___x_1974__overap_6388_; lean_object* v___x_6389_; 
v___x_6381_ = l_Lean_Meta_instAddMessageContextMetaM;
v___x_6382_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__18, &l_Lean_Meta_withImplicitConfig___redArg___closed__18_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__18);
v___x_6383_ = l_Lean_Meta_TransparencyMode_toString(v_transparency_6347_);
v___x_6384_ = l_Lean_stringToMessageData(v___x_6383_);
v___x_6385_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6385_, 0, v___x_6382_);
lean_ctor_set(v___x_6385_, 1, v___x_6384_);
v___x_6386_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__20, &l_Lean_Meta_withImplicitConfig___redArg___closed__20_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__20);
v___x_6387_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_6387_, 0, v___x_6385_);
lean_ctor_set(v___x_6387_, 1, v___x_6386_);
lean_inc_ref(v_toMonadRef_6345_);
v___x_1974__overap_6388_ = l_Lean_addTrace___redArg(v___x_6342_, v___x_6343_, v_toMonadRef_6345_, v___x_6381_, v___x_6378_, v___x_6387_);
lean_inc(v_a_6283_);
lean_inc_ref(v_a_6282_);
lean_inc(v_a_6281_);
lean_inc_ref(v_a_6280_);
v___x_6389_ = lean_apply_5(v___x_1974__overap_6388_, v_a_6280_, v_a_6281_, v_a_6282_, v_a_6283_, lean_box(0));
if (lean_obj_tag(v___x_6389_) == 0)
{
lean_dec_ref_known(v___x_6389_, 1);
v___y_6349_ = v_a_6280_;
v___y_6350_ = v_a_6281_;
v___y_6351_ = v_a_6282_;
v___y_6352_ = v_a_6283_;
goto v___jp_6348_;
}
else
{
lean_object* v_a_6390_; lean_object* v___x_6392_; uint8_t v_isShared_6393_; uint8_t v_isSharedCheck_6397_; 
lean_dec_ref(v_x_6279_);
v_a_6390_ = lean_ctor_get(v___x_6389_, 0);
v_isSharedCheck_6397_ = !lean_is_exclusive(v___x_6389_);
if (v_isSharedCheck_6397_ == 0)
{
v___x_6392_ = v___x_6389_;
v_isShared_6393_ = v_isSharedCheck_6397_;
goto v_resetjp_6391_;
}
else
{
lean_inc(v_a_6390_);
lean_dec(v___x_6389_);
v___x_6392_ = lean_box(0);
v_isShared_6393_ = v_isSharedCheck_6397_;
goto v_resetjp_6391_;
}
v_resetjp_6391_:
{
lean_object* v___x_6395_; 
if (v_isShared_6393_ == 0)
{
v___x_6395_ = v___x_6392_;
goto v_reusejp_6394_;
}
else
{
lean_object* v_reuseFailAlloc_6396_; 
v_reuseFailAlloc_6396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6396_, 0, v_a_6390_);
v___x_6395_ = v_reuseFailAlloc_6396_;
goto v_reusejp_6394_;
}
v_reusejp_6394_:
{
return v___x_6395_;
}
}
}
}
}
}
v___jp_6348_:
{
lean_object* v___x_6353_; uint8_t v_transparency_6354_; uint8_t v___x_6355_; uint8_t v___x_6356_; 
v___x_6353_ = l_Lean_Meta_Context_config(v___y_6349_);
v_transparency_6354_ = lean_ctor_get_uint8(v___x_6353_, 9);
lean_dec_ref(v___x_6353_);
v___x_6355_ = 5;
v___x_6356_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_6354_, v___x_6355_);
if (v___x_6356_ == 0)
{
lean_object* v___x_6357_; 
lean_inc(v___y_6352_);
lean_inc_ref(v___y_6351_);
lean_inc(v___y_6350_);
lean_inc_ref(v___y_6349_);
v___x_6357_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6279_, v___y_6349_, v___y_6350_, v___y_6351_, v___y_6352_);
v___y_6286_ = v___x_6357_;
goto v___jp_6285_;
}
else
{
lean_object* v_keyedConfig_6358_; uint8_t v_trackZetaDelta_6359_; lean_object* v_zetaDeltaSet_6360_; lean_object* v_lctx_6361_; lean_object* v_localInstances_6362_; lean_object* v_defEqCtx_x3f_6363_; lean_object* v_synthPendingDepth_6364_; lean_object* v_customCanUnfoldPredicate_x3f_6365_; uint8_t v_univApprox_6366_; uint8_t v_inTypeClassResolution_6367_; uint8_t v_cacheInferType_6368_; lean_object* v___x_6369_; lean_object* v___x_6370_; lean_object* v___x_6371_; 
v_keyedConfig_6358_ = lean_ctor_get(v___y_6349_, 0);
v_trackZetaDelta_6359_ = lean_ctor_get_uint8(v___y_6349_, sizeof(void*)*7);
v_zetaDeltaSet_6360_ = lean_ctor_get(v___y_6349_, 1);
v_lctx_6361_ = lean_ctor_get(v___y_6349_, 2);
v_localInstances_6362_ = lean_ctor_get(v___y_6349_, 3);
v_defEqCtx_x3f_6363_ = lean_ctor_get(v___y_6349_, 4);
v_synthPendingDepth_6364_ = lean_ctor_get(v___y_6349_, 5);
v_customCanUnfoldPredicate_x3f_6365_ = lean_ctor_get(v___y_6349_, 6);
v_univApprox_6366_ = lean_ctor_get_uint8(v___y_6349_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6367_ = lean_ctor_get_uint8(v___y_6349_, sizeof(void*)*7 + 2);
v_cacheInferType_6368_ = lean_ctor_get_uint8(v___y_6349_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_6358_);
v___x_6369_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_6355_, v_keyedConfig_6358_);
lean_inc(v_customCanUnfoldPredicate_x3f_6365_);
lean_inc(v_synthPendingDepth_6364_);
lean_inc(v_defEqCtx_x3f_6363_);
lean_inc_ref(v_localInstances_6362_);
lean_inc_ref(v_lctx_6361_);
lean_inc(v_zetaDeltaSet_6360_);
v___x_6370_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6370_, 0, v___x_6369_);
lean_ctor_set(v___x_6370_, 1, v_zetaDeltaSet_6360_);
lean_ctor_set(v___x_6370_, 2, v_lctx_6361_);
lean_ctor_set(v___x_6370_, 3, v_localInstances_6362_);
lean_ctor_set(v___x_6370_, 4, v_defEqCtx_x3f_6363_);
lean_ctor_set(v___x_6370_, 5, v_synthPendingDepth_6364_);
lean_ctor_set(v___x_6370_, 6, v_customCanUnfoldPredicate_x3f_6365_);
lean_ctor_set_uint8(v___x_6370_, sizeof(void*)*7, v_trackZetaDelta_6359_);
lean_ctor_set_uint8(v___x_6370_, sizeof(void*)*7 + 1, v_univApprox_6366_);
lean_ctor_set_uint8(v___x_6370_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6367_);
lean_ctor_set_uint8(v___x_6370_, sizeof(void*)*7 + 3, v_cacheInferType_6368_);
lean_inc(v___y_6352_);
lean_inc_ref(v___y_6351_);
lean_inc(v___y_6350_);
v___x_6371_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6279_, v___x_6370_, v___y_6350_, v___y_6351_, v___y_6352_);
v___y_6286_ = v___x_6371_;
goto v___jp_6285_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitConfig___boxed(lean_object* v_00_u03b1_6404_, lean_object* v_x_6405_, lean_object* v_a_6406_, lean_object* v_a_6407_, lean_object* v_a_6408_, lean_object* v_a_6409_, lean_object* v_a_6410_){
_start:
{
lean_object* v_res_6411_; 
v_res_6411_ = l_Lean_Meta_withImplicitConfig(v_00_u03b1_6404_, v_x_6405_, v_a_6406_, v_a_6407_, v_a_6408_, v_a_6409_);
lean_dec(v_a_6409_);
lean_dec_ref(v_a_6408_);
lean_dec(v_a_6407_);
lean_dec_ref(v_a_6406_);
return v_res_6411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExactInstancesConfig___redArg(lean_object* v_x_6412_, lean_object* v_a_6413_, lean_object* v_a_6414_, lean_object* v_a_6415_, lean_object* v_a_6416_){
_start:
{
lean_object* v___y_6419_; lean_object* v___x_6436_; uint8_t v_transparency_6437_; uint8_t v___x_6438_; uint8_t v___x_6439_; 
v___x_6436_ = l_Lean_Meta_Context_config(v_a_6413_);
v_transparency_6437_ = lean_ctor_get_uint8(v___x_6436_, 9);
lean_dec_ref(v___x_6436_);
v___x_6438_ = 3;
v___x_6439_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_6437_, v___x_6438_);
if (v___x_6439_ == 0)
{
lean_object* v_keyedConfig_6440_; uint8_t v_trackZetaDelta_6441_; lean_object* v_zetaDeltaSet_6442_; lean_object* v_lctx_6443_; lean_object* v_localInstances_6444_; lean_object* v_defEqCtx_x3f_6445_; lean_object* v_synthPendingDepth_6446_; lean_object* v_customCanUnfoldPredicate_x3f_6447_; uint8_t v_univApprox_6448_; uint8_t v_inTypeClassResolution_6449_; uint8_t v_cacheInferType_6450_; lean_object* v___x_6451_; lean_object* v___x_6452_; lean_object* v___x_6453_; 
v_keyedConfig_6440_ = lean_ctor_get(v_a_6413_, 0);
v_trackZetaDelta_6441_ = lean_ctor_get_uint8(v_a_6413_, sizeof(void*)*7);
v_zetaDeltaSet_6442_ = lean_ctor_get(v_a_6413_, 1);
v_lctx_6443_ = lean_ctor_get(v_a_6413_, 2);
v_localInstances_6444_ = lean_ctor_get(v_a_6413_, 3);
v_defEqCtx_x3f_6445_ = lean_ctor_get(v_a_6413_, 4);
v_synthPendingDepth_6446_ = lean_ctor_get(v_a_6413_, 5);
v_customCanUnfoldPredicate_x3f_6447_ = lean_ctor_get(v_a_6413_, 6);
v_univApprox_6448_ = lean_ctor_get_uint8(v_a_6413_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6449_ = lean_ctor_get_uint8(v_a_6413_, sizeof(void*)*7 + 2);
v_cacheInferType_6450_ = lean_ctor_get_uint8(v_a_6413_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_6440_);
v___x_6451_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_6438_, v_keyedConfig_6440_);
lean_inc(v_customCanUnfoldPredicate_x3f_6447_);
lean_inc(v_synthPendingDepth_6446_);
lean_inc(v_defEqCtx_x3f_6445_);
lean_inc_ref(v_localInstances_6444_);
lean_inc_ref(v_lctx_6443_);
lean_inc(v_zetaDeltaSet_6442_);
v___x_6452_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6452_, 0, v___x_6451_);
lean_ctor_set(v___x_6452_, 1, v_zetaDeltaSet_6442_);
lean_ctor_set(v___x_6452_, 2, v_lctx_6443_);
lean_ctor_set(v___x_6452_, 3, v_localInstances_6444_);
lean_ctor_set(v___x_6452_, 4, v_defEqCtx_x3f_6445_);
lean_ctor_set(v___x_6452_, 5, v_synthPendingDepth_6446_);
lean_ctor_set(v___x_6452_, 6, v_customCanUnfoldPredicate_x3f_6447_);
lean_ctor_set_uint8(v___x_6452_, sizeof(void*)*7, v_trackZetaDelta_6441_);
lean_ctor_set_uint8(v___x_6452_, sizeof(void*)*7 + 1, v_univApprox_6448_);
lean_ctor_set_uint8(v___x_6452_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6449_);
lean_ctor_set_uint8(v___x_6452_, sizeof(void*)*7 + 3, v_cacheInferType_6450_);
lean_inc(v_a_6416_);
lean_inc_ref(v_a_6415_);
lean_inc(v_a_6414_);
v___x_6453_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6412_, v___x_6452_, v_a_6414_, v_a_6415_, v_a_6416_);
v___y_6419_ = v___x_6453_;
goto v___jp_6418_;
}
else
{
lean_object* v___x_6454_; 
lean_inc(v_a_6416_);
lean_inc_ref(v_a_6415_);
lean_inc(v_a_6414_);
lean_inc_ref(v_a_6413_);
v___x_6454_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6412_, v_a_6413_, v_a_6414_, v_a_6415_, v_a_6416_);
v___y_6419_ = v___x_6454_;
goto v___jp_6418_;
}
v___jp_6418_:
{
if (lean_obj_tag(v___y_6419_) == 0)
{
lean_object* v_a_6420_; lean_object* v___x_6422_; uint8_t v_isShared_6423_; uint8_t v_isSharedCheck_6427_; 
v_a_6420_ = lean_ctor_get(v___y_6419_, 0);
v_isSharedCheck_6427_ = !lean_is_exclusive(v___y_6419_);
if (v_isSharedCheck_6427_ == 0)
{
v___x_6422_ = v___y_6419_;
v_isShared_6423_ = v_isSharedCheck_6427_;
goto v_resetjp_6421_;
}
else
{
lean_inc(v_a_6420_);
lean_dec(v___y_6419_);
v___x_6422_ = lean_box(0);
v_isShared_6423_ = v_isSharedCheck_6427_;
goto v_resetjp_6421_;
}
v_resetjp_6421_:
{
lean_object* v___x_6425_; 
if (v_isShared_6423_ == 0)
{
v___x_6425_ = v___x_6422_;
goto v_reusejp_6424_;
}
else
{
lean_object* v_reuseFailAlloc_6426_; 
v_reuseFailAlloc_6426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6426_, 0, v_a_6420_);
v___x_6425_ = v_reuseFailAlloc_6426_;
goto v_reusejp_6424_;
}
v_reusejp_6424_:
{
return v___x_6425_;
}
}
}
else
{
lean_object* v_a_6428_; lean_object* v___x_6430_; uint8_t v_isShared_6431_; uint8_t v_isSharedCheck_6435_; 
v_a_6428_ = lean_ctor_get(v___y_6419_, 0);
v_isSharedCheck_6435_ = !lean_is_exclusive(v___y_6419_);
if (v_isSharedCheck_6435_ == 0)
{
v___x_6430_ = v___y_6419_;
v_isShared_6431_ = v_isSharedCheck_6435_;
goto v_resetjp_6429_;
}
else
{
lean_inc(v_a_6428_);
lean_dec(v___y_6419_);
v___x_6430_ = lean_box(0);
v_isShared_6431_ = v_isSharedCheck_6435_;
goto v_resetjp_6429_;
}
v_resetjp_6429_:
{
lean_object* v___x_6433_; 
if (v_isShared_6431_ == 0)
{
v___x_6433_ = v___x_6430_;
goto v_reusejp_6432_;
}
else
{
lean_object* v_reuseFailAlloc_6434_; 
v_reuseFailAlloc_6434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6434_, 0, v_a_6428_);
v___x_6433_ = v_reuseFailAlloc_6434_;
goto v_reusejp_6432_;
}
v_reusejp_6432_:
{
return v___x_6433_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExactInstancesConfig___redArg___boxed(lean_object* v_x_6455_, lean_object* v_a_6456_, lean_object* v_a_6457_, lean_object* v_a_6458_, lean_object* v_a_6459_, lean_object* v_a_6460_){
_start:
{
lean_object* v_res_6461_; 
v_res_6461_ = l_Lean_Meta_withExactInstancesConfig___redArg(v_x_6455_, v_a_6456_, v_a_6457_, v_a_6458_, v_a_6459_);
lean_dec(v_a_6459_);
lean_dec_ref(v_a_6458_);
lean_dec(v_a_6457_);
lean_dec_ref(v_a_6456_);
return v_res_6461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExactInstancesConfig(lean_object* v_00_u03b1_6462_, lean_object* v_x_6463_, lean_object* v_a_6464_, lean_object* v_a_6465_, lean_object* v_a_6466_, lean_object* v_a_6467_){
_start:
{
lean_object* v___y_6470_; lean_object* v___x_6487_; uint8_t v_transparency_6488_; uint8_t v___x_6489_; uint8_t v___x_6490_; 
v___x_6487_ = l_Lean_Meta_Context_config(v_a_6464_);
v_transparency_6488_ = lean_ctor_get_uint8(v___x_6487_, 9);
lean_dec_ref(v___x_6487_);
v___x_6489_ = 3;
v___x_6490_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_6488_, v___x_6489_);
if (v___x_6490_ == 0)
{
lean_object* v_keyedConfig_6491_; uint8_t v_trackZetaDelta_6492_; lean_object* v_zetaDeltaSet_6493_; lean_object* v_lctx_6494_; lean_object* v_localInstances_6495_; lean_object* v_defEqCtx_x3f_6496_; lean_object* v_synthPendingDepth_6497_; lean_object* v_customCanUnfoldPredicate_x3f_6498_; uint8_t v_univApprox_6499_; uint8_t v_inTypeClassResolution_6500_; uint8_t v_cacheInferType_6501_; lean_object* v___x_6502_; lean_object* v___x_6503_; lean_object* v___x_6504_; 
v_keyedConfig_6491_ = lean_ctor_get(v_a_6464_, 0);
v_trackZetaDelta_6492_ = lean_ctor_get_uint8(v_a_6464_, sizeof(void*)*7);
v_zetaDeltaSet_6493_ = lean_ctor_get(v_a_6464_, 1);
v_lctx_6494_ = lean_ctor_get(v_a_6464_, 2);
v_localInstances_6495_ = lean_ctor_get(v_a_6464_, 3);
v_defEqCtx_x3f_6496_ = lean_ctor_get(v_a_6464_, 4);
v_synthPendingDepth_6497_ = lean_ctor_get(v_a_6464_, 5);
v_customCanUnfoldPredicate_x3f_6498_ = lean_ctor_get(v_a_6464_, 6);
v_univApprox_6499_ = lean_ctor_get_uint8(v_a_6464_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6500_ = lean_ctor_get_uint8(v_a_6464_, sizeof(void*)*7 + 2);
v_cacheInferType_6501_ = lean_ctor_get_uint8(v_a_6464_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_6491_);
v___x_6502_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_6489_, v_keyedConfig_6491_);
lean_inc(v_customCanUnfoldPredicate_x3f_6498_);
lean_inc(v_synthPendingDepth_6497_);
lean_inc(v_defEqCtx_x3f_6496_);
lean_inc_ref(v_localInstances_6495_);
lean_inc_ref(v_lctx_6494_);
lean_inc(v_zetaDeltaSet_6493_);
v___x_6503_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6503_, 0, v___x_6502_);
lean_ctor_set(v___x_6503_, 1, v_zetaDeltaSet_6493_);
lean_ctor_set(v___x_6503_, 2, v_lctx_6494_);
lean_ctor_set(v___x_6503_, 3, v_localInstances_6495_);
lean_ctor_set(v___x_6503_, 4, v_defEqCtx_x3f_6496_);
lean_ctor_set(v___x_6503_, 5, v_synthPendingDepth_6497_);
lean_ctor_set(v___x_6503_, 6, v_customCanUnfoldPredicate_x3f_6498_);
lean_ctor_set_uint8(v___x_6503_, sizeof(void*)*7, v_trackZetaDelta_6492_);
lean_ctor_set_uint8(v___x_6503_, sizeof(void*)*7 + 1, v_univApprox_6499_);
lean_ctor_set_uint8(v___x_6503_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6500_);
lean_ctor_set_uint8(v___x_6503_, sizeof(void*)*7 + 3, v_cacheInferType_6501_);
lean_inc(v_a_6467_);
lean_inc_ref(v_a_6466_);
lean_inc(v_a_6465_);
v___x_6504_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6463_, v___x_6503_, v_a_6465_, v_a_6466_, v_a_6467_);
v___y_6470_ = v___x_6504_;
goto v___jp_6469_;
}
else
{
lean_object* v___x_6505_; 
lean_inc(v_a_6467_);
lean_inc_ref(v_a_6466_);
lean_inc(v_a_6465_);
lean_inc_ref(v_a_6464_);
v___x_6505_ = l_Lean_Meta_withImplicitConfig___redArg___lam__0(v_x_6463_, v_a_6464_, v_a_6465_, v_a_6466_, v_a_6467_);
v___y_6470_ = v___x_6505_;
goto v___jp_6469_;
}
v___jp_6469_:
{
if (lean_obj_tag(v___y_6470_) == 0)
{
lean_object* v_a_6471_; lean_object* v___x_6473_; uint8_t v_isShared_6474_; uint8_t v_isSharedCheck_6478_; 
v_a_6471_ = lean_ctor_get(v___y_6470_, 0);
v_isSharedCheck_6478_ = !lean_is_exclusive(v___y_6470_);
if (v_isSharedCheck_6478_ == 0)
{
v___x_6473_ = v___y_6470_;
v_isShared_6474_ = v_isSharedCheck_6478_;
goto v_resetjp_6472_;
}
else
{
lean_inc(v_a_6471_);
lean_dec(v___y_6470_);
v___x_6473_ = lean_box(0);
v_isShared_6474_ = v_isSharedCheck_6478_;
goto v_resetjp_6472_;
}
v_resetjp_6472_:
{
lean_object* v___x_6476_; 
if (v_isShared_6474_ == 0)
{
v___x_6476_ = v___x_6473_;
goto v_reusejp_6475_;
}
else
{
lean_object* v_reuseFailAlloc_6477_; 
v_reuseFailAlloc_6477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6477_, 0, v_a_6471_);
v___x_6476_ = v_reuseFailAlloc_6477_;
goto v_reusejp_6475_;
}
v_reusejp_6475_:
{
return v___x_6476_;
}
}
}
else
{
lean_object* v_a_6479_; lean_object* v___x_6481_; uint8_t v_isShared_6482_; uint8_t v_isSharedCheck_6486_; 
v_a_6479_ = lean_ctor_get(v___y_6470_, 0);
v_isSharedCheck_6486_ = !lean_is_exclusive(v___y_6470_);
if (v_isSharedCheck_6486_ == 0)
{
v___x_6481_ = v___y_6470_;
v_isShared_6482_ = v_isSharedCheck_6486_;
goto v_resetjp_6480_;
}
else
{
lean_inc(v_a_6479_);
lean_dec(v___y_6470_);
v___x_6481_ = lean_box(0);
v_isShared_6482_ = v_isSharedCheck_6486_;
goto v_resetjp_6480_;
}
v_resetjp_6480_:
{
lean_object* v___x_6484_; 
if (v_isShared_6482_ == 0)
{
v___x_6484_ = v___x_6481_;
goto v_reusejp_6483_;
}
else
{
lean_object* v_reuseFailAlloc_6485_; 
v_reuseFailAlloc_6485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6485_, 0, v_a_6479_);
v___x_6484_ = v_reuseFailAlloc_6485_;
goto v_reusejp_6483_;
}
v_reusejp_6483_:
{
return v___x_6484_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExactInstancesConfig___boxed(lean_object* v_00_u03b1_6506_, lean_object* v_x_6507_, lean_object* v_a_6508_, lean_object* v_a_6509_, lean_object* v_a_6510_, lean_object* v_a_6511_, lean_object* v_a_6512_){
_start:
{
lean_object* v_res_6513_; 
v_res_6513_ = l_Lean_Meta_withExactInstancesConfig(v_00_u03b1_6506_, v_x_6507_, v_a_6508_, v_a_6509_, v_a_6510_, v_a_6511_);
lean_dec(v_a_6511_);
lean_dec_ref(v_a_6510_);
lean_dec(v_a_6509_);
lean_dec_ref(v_a_6508_);
return v_res_6513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_respectTransparencyAtTypes___redArg(lean_object* v_a_6514_){
_start:
{
uint16_t v_optionFlags_6516_; uint16_t v___x_6517_; uint16_t v___x_6518_; uint16_t v___x_6519_; uint8_t v___x_6520_; 
v_optionFlags_6516_ = lean_ctor_get_uint16(v_a_6514_, sizeof(void*)*3);
v___x_6517_ = 2;
v___x_6518_ = lean_uint16_land(v_optionFlags_6516_, v___x_6517_);
v___x_6519_ = 0;
v___x_6520_ = lean_uint16_dec_eq(v___x_6518_, v___x_6519_);
if (v___x_6520_ == 0)
{
uint16_t v___x_6521_; uint16_t v___x_6522_; uint8_t v___x_6523_; 
v___x_6521_ = 1;
v___x_6522_ = lean_uint16_land(v_optionFlags_6516_, v___x_6521_);
v___x_6523_ = lean_uint16_dec_eq(v___x_6522_, v___x_6519_);
if (v___x_6523_ == 0)
{
uint8_t v___x_6524_; lean_object* v___x_6525_; lean_object* v___x_6526_; 
v___x_6524_ = 1;
v___x_6525_ = lean_box(v___x_6524_);
v___x_6526_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6526_, 0, v___x_6525_);
return v___x_6526_;
}
else
{
lean_object* v___x_6527_; lean_object* v___x_6528_; 
v___x_6527_ = lean_box(v___x_6520_);
v___x_6528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6528_, 0, v___x_6527_);
return v___x_6528_;
}
}
else
{
uint8_t v___x_6529_; lean_object* v___x_6530_; lean_object* v___x_6531_; 
v___x_6529_ = 0;
v___x_6530_ = lean_box(v___x_6529_);
v___x_6531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6531_, 0, v___x_6530_);
return v___x_6531_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_respectTransparencyAtTypes___redArg___boxed(lean_object* v_a_6532_, lean_object* v_a_6533_){
_start:
{
lean_object* v_res_6534_; 
v_res_6534_ = l_Lean_Meta_respectTransparencyAtTypes___redArg(v_a_6532_);
lean_dec_ref(v_a_6532_);
return v_res_6534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_respectTransparencyAtTypes(lean_object* v_a_6535_, lean_object* v_a_6536_){
_start:
{
uint16_t v_optionFlags_6538_; uint16_t v___x_6539_; uint16_t v___x_6540_; uint16_t v___x_6541_; uint8_t v___x_6542_; 
v_optionFlags_6538_ = lean_ctor_get_uint16(v_a_6535_, sizeof(void*)*3);
v___x_6539_ = 2;
v___x_6540_ = lean_uint16_land(v_optionFlags_6538_, v___x_6539_);
v___x_6541_ = 0;
v___x_6542_ = lean_uint16_dec_eq(v___x_6540_, v___x_6541_);
if (v___x_6542_ == 0)
{
uint16_t v___x_6543_; uint16_t v___x_6544_; uint8_t v___x_6545_; 
v___x_6543_ = 1;
v___x_6544_ = lean_uint16_land(v_optionFlags_6538_, v___x_6543_);
v___x_6545_ = lean_uint16_dec_eq(v___x_6544_, v___x_6541_);
if (v___x_6545_ == 0)
{
uint8_t v___x_6546_; lean_object* v___x_6547_; lean_object* v___x_6548_; 
v___x_6546_ = 1;
v___x_6547_ = lean_box(v___x_6546_);
v___x_6548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6548_, 0, v___x_6547_);
return v___x_6548_;
}
else
{
lean_object* v___x_6549_; lean_object* v___x_6550_; 
v___x_6549_ = lean_box(v___x_6542_);
v___x_6550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6550_, 0, v___x_6549_);
return v___x_6550_;
}
}
else
{
uint8_t v___x_6551_; lean_object* v___x_6552_; lean_object* v___x_6553_; 
v___x_6551_ = 0;
v___x_6552_ = lean_box(v___x_6551_);
v___x_6553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6553_, 0, v___x_6552_);
return v___x_6553_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_respectTransparencyAtTypes___boxed(lean_object* v_a_6554_, lean_object* v_a_6555_, lean_object* v_a_6556_){
_start:
{
lean_object* v_res_6557_; 
v_res_6557_ = l_Lean_Meta_respectTransparencyAtTypes(v_a_6554_, v_a_6555_);
lean_dec(v_a_6555_);
lean_dec_ref(v_a_6554_);
return v_res_6557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__0(lean_object* v_defEq_6558_, lean_object* v_expectedType_6559_, lean_object* v_vType_6560_, lean_object* v___y_6561_, lean_object* v___y_6562_, lean_object* v___y_6563_, lean_object* v___y_6564_){
_start:
{
lean_object* v___x_6613_; uint8_t v_beta_6614_; 
v___x_6613_ = l_Lean_Meta_Context_config(v___y_6561_);
v_beta_6614_ = lean_ctor_get_uint8(v___x_6613_, 13);
if (v_beta_6614_ == 0)
{
lean_dec_ref(v___x_6613_);
goto v___jp_6566_;
}
else
{
uint8_t v_iota_6615_; 
v_iota_6615_ = lean_ctor_get_uint8(v___x_6613_, 12);
if (v_iota_6615_ == 0)
{
lean_dec_ref(v___x_6613_);
goto v___jp_6566_;
}
else
{
uint8_t v_zeta_6616_; 
v_zeta_6616_ = lean_ctor_get_uint8(v___x_6613_, 15);
if (v_zeta_6616_ == 0)
{
lean_dec_ref(v___x_6613_);
goto v___jp_6566_;
}
else
{
uint8_t v_zetaHave_6617_; 
v_zetaHave_6617_ = lean_ctor_get_uint8(v___x_6613_, 18);
if (v_zetaHave_6617_ == 0)
{
lean_dec_ref(v___x_6613_);
goto v___jp_6566_;
}
else
{
uint8_t v_zetaDelta_6618_; 
v_zetaDelta_6618_ = lean_ctor_get_uint8(v___x_6613_, 16);
if (v_zetaDelta_6618_ == 0)
{
lean_dec_ref(v___x_6613_);
goto v___jp_6566_;
}
else
{
uint8_t v_proj_6619_; lean_object* v___x_6620_; lean_object* v___x_6621_; lean_object* v___x_6622_; uint8_t v___x_6623_; 
v_proj_6619_ = lean_ctor_get_uint8(v___x_6613_, 14);
lean_dec_ref(v___x_6613_);
v___x_6620_ = lean_box(v_proj_6619_);
v___x_6621_ = lean_obj_tag_nat(v___x_6620_);
lean_dec(v___x_6620_);
v___x_6622_ = lean_unsigned_to_nat(2u);
v___x_6623_ = lean_nat_dec_eq(v___x_6621_, v___x_6622_);
if (v___x_6623_ == 0)
{
goto v___jp_6566_;
}
else
{
lean_object* v___x_6624_; 
v___x_6624_ = lean_apply_7(v_defEq_6558_, v_expectedType_6559_, v_vType_6560_, v___y_6561_, v___y_6562_, v___y_6563_, v___y_6564_, lean_box(0));
return v___x_6624_;
}
}
}
}
}
}
v___jp_6566_:
{
lean_object* v___x_6567_; uint8_t v_foApprox_6568_; uint8_t v_ctxApprox_6569_; uint8_t v_quasiPatternApprox_6570_; uint8_t v_constApprox_6571_; uint8_t v_isDefEqStuckEx_6572_; uint8_t v_unificationHints_6573_; uint8_t v_proofIrrelevance_6574_; uint8_t v_assignSyntheticOpaque_6575_; uint8_t v_offsetCnstrs_6576_; uint8_t v_transparency_6577_; uint8_t v_etaStruct_6578_; uint8_t v_univApprox_6579_; uint8_t v_zetaUnused_6580_; uint8_t v_canUnfoldPredicateConfig_6581_; uint8_t v_stringLitToCtor_6582_; lean_object* v___x_6584_; uint8_t v_isShared_6585_; uint8_t v_isSharedCheck_6612_; 
v___x_6567_ = l_Lean_Meta_Context_config(v___y_6561_);
v_foApprox_6568_ = lean_ctor_get_uint8(v___x_6567_, 0);
v_ctxApprox_6569_ = lean_ctor_get_uint8(v___x_6567_, 1);
v_quasiPatternApprox_6570_ = lean_ctor_get_uint8(v___x_6567_, 2);
v_constApprox_6571_ = lean_ctor_get_uint8(v___x_6567_, 3);
v_isDefEqStuckEx_6572_ = lean_ctor_get_uint8(v___x_6567_, 4);
v_unificationHints_6573_ = lean_ctor_get_uint8(v___x_6567_, 5);
v_proofIrrelevance_6574_ = lean_ctor_get_uint8(v___x_6567_, 6);
v_assignSyntheticOpaque_6575_ = lean_ctor_get_uint8(v___x_6567_, 7);
v_offsetCnstrs_6576_ = lean_ctor_get_uint8(v___x_6567_, 8);
v_transparency_6577_ = lean_ctor_get_uint8(v___x_6567_, 9);
v_etaStruct_6578_ = lean_ctor_get_uint8(v___x_6567_, 10);
v_univApprox_6579_ = lean_ctor_get_uint8(v___x_6567_, 11);
v_zetaUnused_6580_ = lean_ctor_get_uint8(v___x_6567_, 17);
v_canUnfoldPredicateConfig_6581_ = lean_ctor_get_uint8(v___x_6567_, 19);
v_stringLitToCtor_6582_ = lean_ctor_get_uint8(v___x_6567_, 20);
v_isSharedCheck_6612_ = !lean_is_exclusive(v___x_6567_);
if (v_isSharedCheck_6612_ == 0)
{
v___x_6584_ = v___x_6567_;
v_isShared_6585_ = v_isSharedCheck_6612_;
goto v_resetjp_6583_;
}
else
{
lean_dec(v___x_6567_);
v___x_6584_ = lean_box(0);
v_isShared_6585_ = v_isSharedCheck_6612_;
goto v_resetjp_6583_;
}
v_resetjp_6583_:
{
uint8_t v___x_6586_; uint8_t v___x_6587_; lean_object* v___x_6589_; 
v___x_6586_ = 1;
v___x_6587_ = 2;
if (v_isShared_6585_ == 0)
{
v___x_6589_ = v___x_6584_;
goto v_reusejp_6588_;
}
else
{
lean_object* v_reuseFailAlloc_6611_; 
v_reuseFailAlloc_6611_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 0, v_foApprox_6568_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 1, v_ctxApprox_6569_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 2, v_quasiPatternApprox_6570_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 3, v_constApprox_6571_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 4, v_isDefEqStuckEx_6572_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 5, v_unificationHints_6573_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 6, v_proofIrrelevance_6574_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 7, v_assignSyntheticOpaque_6575_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 8, v_offsetCnstrs_6576_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 9, v_transparency_6577_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 10, v_etaStruct_6578_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 11, v_univApprox_6579_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 17, v_zetaUnused_6580_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 19, v_canUnfoldPredicateConfig_6581_);
lean_ctor_set_uint8(v_reuseFailAlloc_6611_, 20, v_stringLitToCtor_6582_);
v___x_6589_ = v_reuseFailAlloc_6611_;
goto v_reusejp_6588_;
}
v_reusejp_6588_:
{
uint8_t v_trackZetaDelta_6590_; lean_object* v_zetaDeltaSet_6591_; lean_object* v_lctx_6592_; lean_object* v_localInstances_6593_; lean_object* v_defEqCtx_x3f_6594_; lean_object* v_synthPendingDepth_6595_; lean_object* v_customCanUnfoldPredicate_x3f_6596_; uint8_t v_univApprox_6597_; uint8_t v_inTypeClassResolution_6598_; uint8_t v_cacheInferType_6599_; lean_object* v___x_6601_; uint8_t v_isShared_6602_; uint8_t v_isSharedCheck_6609_; 
lean_ctor_set_uint8(v___x_6589_, 12, v___x_6586_);
lean_ctor_set_uint8(v___x_6589_, 13, v___x_6586_);
lean_ctor_set_uint8(v___x_6589_, 14, v___x_6587_);
lean_ctor_set_uint8(v___x_6589_, 15, v___x_6586_);
lean_ctor_set_uint8(v___x_6589_, 16, v___x_6586_);
lean_ctor_set_uint8(v___x_6589_, 18, v___x_6586_);
v_trackZetaDelta_6590_ = lean_ctor_get_uint8(v___y_6561_, sizeof(void*)*7);
v_zetaDeltaSet_6591_ = lean_ctor_get(v___y_6561_, 1);
v_lctx_6592_ = lean_ctor_get(v___y_6561_, 2);
v_localInstances_6593_ = lean_ctor_get(v___y_6561_, 3);
v_defEqCtx_x3f_6594_ = lean_ctor_get(v___y_6561_, 4);
v_synthPendingDepth_6595_ = lean_ctor_get(v___y_6561_, 5);
v_customCanUnfoldPredicate_x3f_6596_ = lean_ctor_get(v___y_6561_, 6);
v_univApprox_6597_ = lean_ctor_get_uint8(v___y_6561_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6598_ = lean_ctor_get_uint8(v___y_6561_, sizeof(void*)*7 + 2);
v_cacheInferType_6599_ = lean_ctor_get_uint8(v___y_6561_, sizeof(void*)*7 + 3);
v_isSharedCheck_6609_ = !lean_is_exclusive(v___y_6561_);
if (v_isSharedCheck_6609_ == 0)
{
lean_object* v_unused_6610_; 
v_unused_6610_ = lean_ctor_get(v___y_6561_, 0);
lean_dec(v_unused_6610_);
v___x_6601_ = v___y_6561_;
v_isShared_6602_ = v_isSharedCheck_6609_;
goto v_resetjp_6600_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_6596_);
lean_inc(v_synthPendingDepth_6595_);
lean_inc(v_defEqCtx_x3f_6594_);
lean_inc(v_localInstances_6593_);
lean_inc(v_lctx_6592_);
lean_inc(v_zetaDeltaSet_6591_);
lean_dec(v___y_6561_);
v___x_6601_ = lean_box(0);
v_isShared_6602_ = v_isSharedCheck_6609_;
goto v_resetjp_6600_;
}
v_resetjp_6600_:
{
uint64_t v___x_6603_; lean_object* v___x_6604_; lean_object* v___x_6606_; 
v___x_6603_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_6589_);
v___x_6604_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_6604_, 0, v___x_6589_);
lean_ctor_set_uint64(v___x_6604_, sizeof(void*)*1, v___x_6603_);
if (v_isShared_6602_ == 0)
{
lean_ctor_set(v___x_6601_, 0, v___x_6604_);
v___x_6606_ = v___x_6601_;
goto v_reusejp_6605_;
}
else
{
lean_object* v_reuseFailAlloc_6608_; 
v_reuseFailAlloc_6608_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_6608_, 0, v___x_6604_);
lean_ctor_set(v_reuseFailAlloc_6608_, 1, v_zetaDeltaSet_6591_);
lean_ctor_set(v_reuseFailAlloc_6608_, 2, v_lctx_6592_);
lean_ctor_set(v_reuseFailAlloc_6608_, 3, v_localInstances_6593_);
lean_ctor_set(v_reuseFailAlloc_6608_, 4, v_defEqCtx_x3f_6594_);
lean_ctor_set(v_reuseFailAlloc_6608_, 5, v_synthPendingDepth_6595_);
lean_ctor_set(v_reuseFailAlloc_6608_, 6, v_customCanUnfoldPredicate_x3f_6596_);
lean_ctor_set_uint8(v_reuseFailAlloc_6608_, sizeof(void*)*7, v_trackZetaDelta_6590_);
lean_ctor_set_uint8(v_reuseFailAlloc_6608_, sizeof(void*)*7 + 1, v_univApprox_6597_);
lean_ctor_set_uint8(v_reuseFailAlloc_6608_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6598_);
lean_ctor_set_uint8(v_reuseFailAlloc_6608_, sizeof(void*)*7 + 3, v_cacheInferType_6599_);
v___x_6606_ = v_reuseFailAlloc_6608_;
goto v_reusejp_6605_;
}
v_reusejp_6605_:
{
lean_object* v___x_6607_; 
v___x_6607_ = lean_apply_7(v_defEq_6558_, v_expectedType_6559_, v_vType_6560_, v___x_6606_, v___y_6562_, v___y_6563_, v___y_6564_, lean_box(0));
return v___x_6607_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__0___boxed(lean_object* v_defEq_6625_, lean_object* v_expectedType_6626_, lean_object* v_vType_6627_, lean_object* v___y_6628_, lean_object* v___y_6629_, lean_object* v___y_6630_, lean_object* v___y_6631_, lean_object* v___y_6632_){
_start:
{
lean_object* v_res_6633_; 
v_res_6633_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__0(v_defEq_6625_, v_expectedType_6626_, v_vType_6627_, v___y_6628_, v___y_6629_, v___y_6630_, v___y_6631_);
return v_res_6633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__1(uint8_t v_okAtHigherTransparency_6634_, lean_object* v_defEq_6635_, lean_object* v_body_6636_, lean_object* v_a_6637_, lean_object* v___y_6638_, lean_object* v___y_6639_, lean_object* v___y_6640_, lean_object* v___y_6641_){
_start:
{
lean_object* v___x_6689_; uint8_t v_beta_6690_; 
v___x_6689_ = l_Lean_Meta_Context_config(v___y_6638_);
v_beta_6690_ = lean_ctor_get_uint8(v___x_6689_, 13);
if (v_beta_6690_ == 0)
{
lean_dec_ref(v___x_6689_);
goto v___jp_6643_;
}
else
{
uint8_t v_iota_6691_; 
v_iota_6691_ = lean_ctor_get_uint8(v___x_6689_, 12);
if (v_iota_6691_ == 0)
{
lean_dec_ref(v___x_6689_);
goto v___jp_6643_;
}
else
{
uint8_t v_zeta_6692_; 
v_zeta_6692_ = lean_ctor_get_uint8(v___x_6689_, 15);
if (v_zeta_6692_ == 0)
{
lean_dec_ref(v___x_6689_);
goto v___jp_6643_;
}
else
{
uint8_t v_zetaHave_6693_; 
v_zetaHave_6693_ = lean_ctor_get_uint8(v___x_6689_, 18);
if (v_zetaHave_6693_ == 0)
{
lean_dec_ref(v___x_6689_);
goto v___jp_6643_;
}
else
{
uint8_t v_zetaDelta_6694_; 
v_zetaDelta_6694_ = lean_ctor_get_uint8(v___x_6689_, 16);
if (v_zetaDelta_6694_ == 0)
{
lean_dec_ref(v___x_6689_);
goto v___jp_6643_;
}
else
{
uint8_t v_proj_6695_; lean_object* v___x_6696_; lean_object* v___x_6697_; lean_object* v___x_6698_; uint8_t v___x_6699_; 
v_proj_6695_ = lean_ctor_get_uint8(v___x_6689_, 14);
lean_dec_ref(v___x_6689_);
v___x_6696_ = lean_box(v_proj_6695_);
v___x_6697_ = lean_obj_tag_nat(v___x_6696_);
lean_dec(v___x_6696_);
v___x_6698_ = lean_unsigned_to_nat(2u);
v___x_6699_ = lean_nat_dec_eq(v___x_6697_, v___x_6698_);
if (v___x_6699_ == 0)
{
goto v___jp_6643_;
}
else
{
lean_object* v___x_6700_; 
v___x_6700_ = lean_apply_7(v_defEq_6635_, v_body_6636_, v_a_6637_, v___y_6638_, v___y_6639_, v___y_6640_, v___y_6641_, lean_box(0));
return v___x_6700_;
}
}
}
}
}
}
v___jp_6643_:
{
lean_object* v___x_6644_; uint8_t v_foApprox_6645_; uint8_t v_ctxApprox_6646_; uint8_t v_quasiPatternApprox_6647_; uint8_t v_constApprox_6648_; uint8_t v_isDefEqStuckEx_6649_; uint8_t v_unificationHints_6650_; uint8_t v_proofIrrelevance_6651_; uint8_t v_assignSyntheticOpaque_6652_; uint8_t v_offsetCnstrs_6653_; uint8_t v_transparency_6654_; uint8_t v_etaStruct_6655_; uint8_t v_univApprox_6656_; uint8_t v_zetaUnused_6657_; uint8_t v_canUnfoldPredicateConfig_6658_; uint8_t v_stringLitToCtor_6659_; lean_object* v___x_6661_; uint8_t v_isShared_6662_; uint8_t v_isSharedCheck_6688_; 
v___x_6644_ = l_Lean_Meta_Context_config(v___y_6638_);
v_foApprox_6645_ = lean_ctor_get_uint8(v___x_6644_, 0);
v_ctxApprox_6646_ = lean_ctor_get_uint8(v___x_6644_, 1);
v_quasiPatternApprox_6647_ = lean_ctor_get_uint8(v___x_6644_, 2);
v_constApprox_6648_ = lean_ctor_get_uint8(v___x_6644_, 3);
v_isDefEqStuckEx_6649_ = lean_ctor_get_uint8(v___x_6644_, 4);
v_unificationHints_6650_ = lean_ctor_get_uint8(v___x_6644_, 5);
v_proofIrrelevance_6651_ = lean_ctor_get_uint8(v___x_6644_, 6);
v_assignSyntheticOpaque_6652_ = lean_ctor_get_uint8(v___x_6644_, 7);
v_offsetCnstrs_6653_ = lean_ctor_get_uint8(v___x_6644_, 8);
v_transparency_6654_ = lean_ctor_get_uint8(v___x_6644_, 9);
v_etaStruct_6655_ = lean_ctor_get_uint8(v___x_6644_, 10);
v_univApprox_6656_ = lean_ctor_get_uint8(v___x_6644_, 11);
v_zetaUnused_6657_ = lean_ctor_get_uint8(v___x_6644_, 17);
v_canUnfoldPredicateConfig_6658_ = lean_ctor_get_uint8(v___x_6644_, 19);
v_stringLitToCtor_6659_ = lean_ctor_get_uint8(v___x_6644_, 20);
v_isSharedCheck_6688_ = !lean_is_exclusive(v___x_6644_);
if (v_isSharedCheck_6688_ == 0)
{
v___x_6661_ = v___x_6644_;
v_isShared_6662_ = v_isSharedCheck_6688_;
goto v_resetjp_6660_;
}
else
{
lean_dec(v___x_6644_);
v___x_6661_ = lean_box(0);
v_isShared_6662_ = v_isSharedCheck_6688_;
goto v_resetjp_6660_;
}
v_resetjp_6660_:
{
uint8_t v___x_6663_; lean_object* v___x_6665_; 
v___x_6663_ = 2;
if (v_isShared_6662_ == 0)
{
v___x_6665_ = v___x_6661_;
goto v_reusejp_6664_;
}
else
{
lean_object* v_reuseFailAlloc_6687_; 
v_reuseFailAlloc_6687_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 0, v_foApprox_6645_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 1, v_ctxApprox_6646_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 2, v_quasiPatternApprox_6647_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 3, v_constApprox_6648_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 4, v_isDefEqStuckEx_6649_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 5, v_unificationHints_6650_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 6, v_proofIrrelevance_6651_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 7, v_assignSyntheticOpaque_6652_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 8, v_offsetCnstrs_6653_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 9, v_transparency_6654_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 10, v_etaStruct_6655_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 11, v_univApprox_6656_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 17, v_zetaUnused_6657_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 19, v_canUnfoldPredicateConfig_6658_);
lean_ctor_set_uint8(v_reuseFailAlloc_6687_, 20, v_stringLitToCtor_6659_);
v___x_6665_ = v_reuseFailAlloc_6687_;
goto v_reusejp_6664_;
}
v_reusejp_6664_:
{
uint8_t v_trackZetaDelta_6666_; lean_object* v_zetaDeltaSet_6667_; lean_object* v_lctx_6668_; lean_object* v_localInstances_6669_; lean_object* v_defEqCtx_x3f_6670_; lean_object* v_synthPendingDepth_6671_; lean_object* v_customCanUnfoldPredicate_x3f_6672_; uint8_t v_univApprox_6673_; uint8_t v_inTypeClassResolution_6674_; uint8_t v_cacheInferType_6675_; lean_object* v___x_6677_; uint8_t v_isShared_6678_; uint8_t v_isSharedCheck_6685_; 
lean_ctor_set_uint8(v___x_6665_, 12, v_okAtHigherTransparency_6634_);
lean_ctor_set_uint8(v___x_6665_, 13, v_okAtHigherTransparency_6634_);
lean_ctor_set_uint8(v___x_6665_, 14, v___x_6663_);
lean_ctor_set_uint8(v___x_6665_, 15, v_okAtHigherTransparency_6634_);
lean_ctor_set_uint8(v___x_6665_, 16, v_okAtHigherTransparency_6634_);
lean_ctor_set_uint8(v___x_6665_, 18, v_okAtHigherTransparency_6634_);
v_trackZetaDelta_6666_ = lean_ctor_get_uint8(v___y_6638_, sizeof(void*)*7);
v_zetaDeltaSet_6667_ = lean_ctor_get(v___y_6638_, 1);
v_lctx_6668_ = lean_ctor_get(v___y_6638_, 2);
v_localInstances_6669_ = lean_ctor_get(v___y_6638_, 3);
v_defEqCtx_x3f_6670_ = lean_ctor_get(v___y_6638_, 4);
v_synthPendingDepth_6671_ = lean_ctor_get(v___y_6638_, 5);
v_customCanUnfoldPredicate_x3f_6672_ = lean_ctor_get(v___y_6638_, 6);
v_univApprox_6673_ = lean_ctor_get_uint8(v___y_6638_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6674_ = lean_ctor_get_uint8(v___y_6638_, sizeof(void*)*7 + 2);
v_cacheInferType_6675_ = lean_ctor_get_uint8(v___y_6638_, sizeof(void*)*7 + 3);
v_isSharedCheck_6685_ = !lean_is_exclusive(v___y_6638_);
if (v_isSharedCheck_6685_ == 0)
{
lean_object* v_unused_6686_; 
v_unused_6686_ = lean_ctor_get(v___y_6638_, 0);
lean_dec(v_unused_6686_);
v___x_6677_ = v___y_6638_;
v_isShared_6678_ = v_isSharedCheck_6685_;
goto v_resetjp_6676_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_6672_);
lean_inc(v_synthPendingDepth_6671_);
lean_inc(v_defEqCtx_x3f_6670_);
lean_inc(v_localInstances_6669_);
lean_inc(v_lctx_6668_);
lean_inc(v_zetaDeltaSet_6667_);
lean_dec(v___y_6638_);
v___x_6677_ = lean_box(0);
v_isShared_6678_ = v_isSharedCheck_6685_;
goto v_resetjp_6676_;
}
v_resetjp_6676_:
{
uint64_t v___x_6679_; lean_object* v___x_6680_; lean_object* v___x_6682_; 
v___x_6679_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_6665_);
v___x_6680_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_6680_, 0, v___x_6665_);
lean_ctor_set_uint64(v___x_6680_, sizeof(void*)*1, v___x_6679_);
if (v_isShared_6678_ == 0)
{
lean_ctor_set(v___x_6677_, 0, v___x_6680_);
v___x_6682_ = v___x_6677_;
goto v_reusejp_6681_;
}
else
{
lean_object* v_reuseFailAlloc_6684_; 
v_reuseFailAlloc_6684_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_6684_, 0, v___x_6680_);
lean_ctor_set(v_reuseFailAlloc_6684_, 1, v_zetaDeltaSet_6667_);
lean_ctor_set(v_reuseFailAlloc_6684_, 2, v_lctx_6668_);
lean_ctor_set(v_reuseFailAlloc_6684_, 3, v_localInstances_6669_);
lean_ctor_set(v_reuseFailAlloc_6684_, 4, v_defEqCtx_x3f_6670_);
lean_ctor_set(v_reuseFailAlloc_6684_, 5, v_synthPendingDepth_6671_);
lean_ctor_set(v_reuseFailAlloc_6684_, 6, v_customCanUnfoldPredicate_x3f_6672_);
lean_ctor_set_uint8(v_reuseFailAlloc_6684_, sizeof(void*)*7, v_trackZetaDelta_6666_);
lean_ctor_set_uint8(v_reuseFailAlloc_6684_, sizeof(void*)*7 + 1, v_univApprox_6673_);
lean_ctor_set_uint8(v_reuseFailAlloc_6684_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6674_);
lean_ctor_set_uint8(v_reuseFailAlloc_6684_, sizeof(void*)*7 + 3, v_cacheInferType_6675_);
v___x_6682_ = v_reuseFailAlloc_6684_;
goto v_reusejp_6681_;
}
v_reusejp_6681_:
{
lean_object* v___x_6683_; 
v___x_6683_ = lean_apply_7(v_defEq_6635_, v_body_6636_, v_a_6637_, v___x_6682_, v___y_6639_, v___y_6640_, v___y_6641_, lean_box(0));
return v___x_6683_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__1___boxed(lean_object* v_okAtHigherTransparency_6701_, lean_object* v_defEq_6702_, lean_object* v_body_6703_, lean_object* v_a_6704_, lean_object* v___y_6705_, lean_object* v___y_6706_, lean_object* v___y_6707_, lean_object* v___y_6708_, lean_object* v___y_6709_){
_start:
{
uint8_t v_okAtHigherTransparency_boxed_6710_; lean_object* v_res_6711_; 
v_okAtHigherTransparency_boxed_6710_ = lean_unbox(v_okAtHigherTransparency_6701_);
v_res_6711_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__1(v_okAtHigherTransparency_boxed_6710_, v_defEq_6702_, v_body_6703_, v_a_6704_, v___y_6705_, v___y_6706_, v___y_6707_, v___y_6708_);
return v_res_6711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__2(uint8_t v_okAtHigherTransparency_6712_, lean_object* v_vType_6713_, lean_object* v_xs_6714_, lean_object* v___y_6715_, lean_object* v___y_6716_, lean_object* v___y_6717_, lean_object* v___y_6718_){
_start:
{
lean_object* v___x_6766_; uint8_t v_beta_6767_; 
v___x_6766_ = l_Lean_Meta_Context_config(v___y_6715_);
v_beta_6767_ = lean_ctor_get_uint8(v___x_6766_, 13);
if (v_beta_6767_ == 0)
{
lean_dec_ref(v___x_6766_);
goto v___jp_6720_;
}
else
{
uint8_t v_iota_6768_; 
v_iota_6768_ = lean_ctor_get_uint8(v___x_6766_, 12);
if (v_iota_6768_ == 0)
{
lean_dec_ref(v___x_6766_);
goto v___jp_6720_;
}
else
{
uint8_t v_zeta_6769_; 
v_zeta_6769_ = lean_ctor_get_uint8(v___x_6766_, 15);
if (v_zeta_6769_ == 0)
{
lean_dec_ref(v___x_6766_);
goto v___jp_6720_;
}
else
{
uint8_t v_zetaHave_6770_; 
v_zetaHave_6770_ = lean_ctor_get_uint8(v___x_6766_, 18);
if (v_zetaHave_6770_ == 0)
{
lean_dec_ref(v___x_6766_);
goto v___jp_6720_;
}
else
{
uint8_t v_zetaDelta_6771_; 
v_zetaDelta_6771_ = lean_ctor_get_uint8(v___x_6766_, 16);
if (v_zetaDelta_6771_ == 0)
{
lean_dec_ref(v___x_6766_);
goto v___jp_6720_;
}
else
{
uint8_t v_etaStruct_6772_; uint8_t v_proj_6773_; lean_object* v___x_6774_; lean_object* v___x_6775_; lean_object* v___x_6776_; uint8_t v___x_6777_; 
v_etaStruct_6772_ = lean_ctor_get_uint8(v___x_6766_, 10);
v_proj_6773_ = lean_ctor_get_uint8(v___x_6766_, 14);
lean_dec_ref(v___x_6766_);
v___x_6774_ = lean_box(v_proj_6773_);
v___x_6775_ = lean_obj_tag_nat(v___x_6774_);
lean_dec(v___x_6774_);
v___x_6776_ = lean_unsigned_to_nat(2u);
v___x_6777_ = lean_nat_dec_eq(v___x_6775_, v___x_6776_);
if (v___x_6777_ == 0)
{
goto v___jp_6720_;
}
else
{
uint8_t v___x_6778_; uint8_t v___x_6779_; 
v___x_6778_ = 0;
v___x_6779_ = l_Lean_Meta_instBEqEtaStructMode_beq(v_etaStruct_6772_, v___x_6778_);
if (v___x_6779_ == 0)
{
goto v___jp_6720_;
}
else
{
lean_object* v___x_6780_; 
v___x_6780_ = l_Lean_Meta_instantiateForall(v_vType_6713_, v_xs_6714_, v___y_6715_, v___y_6716_, v___y_6717_, v___y_6718_);
lean_dec_ref(v___y_6715_);
return v___x_6780_;
}
}
}
}
}
}
}
v___jp_6720_:
{
lean_object* v___x_6721_; uint8_t v_foApprox_6722_; uint8_t v_ctxApprox_6723_; uint8_t v_quasiPatternApprox_6724_; uint8_t v_constApprox_6725_; uint8_t v_isDefEqStuckEx_6726_; uint8_t v_unificationHints_6727_; uint8_t v_proofIrrelevance_6728_; uint8_t v_assignSyntheticOpaque_6729_; uint8_t v_offsetCnstrs_6730_; uint8_t v_transparency_6731_; uint8_t v_univApprox_6732_; uint8_t v_zetaUnused_6733_; uint8_t v_canUnfoldPredicateConfig_6734_; uint8_t v_stringLitToCtor_6735_; lean_object* v___x_6737_; uint8_t v_isShared_6738_; uint8_t v_isSharedCheck_6765_; 
v___x_6721_ = l_Lean_Meta_Context_config(v___y_6715_);
v_foApprox_6722_ = lean_ctor_get_uint8(v___x_6721_, 0);
v_ctxApprox_6723_ = lean_ctor_get_uint8(v___x_6721_, 1);
v_quasiPatternApprox_6724_ = lean_ctor_get_uint8(v___x_6721_, 2);
v_constApprox_6725_ = lean_ctor_get_uint8(v___x_6721_, 3);
v_isDefEqStuckEx_6726_ = lean_ctor_get_uint8(v___x_6721_, 4);
v_unificationHints_6727_ = lean_ctor_get_uint8(v___x_6721_, 5);
v_proofIrrelevance_6728_ = lean_ctor_get_uint8(v___x_6721_, 6);
v_assignSyntheticOpaque_6729_ = lean_ctor_get_uint8(v___x_6721_, 7);
v_offsetCnstrs_6730_ = lean_ctor_get_uint8(v___x_6721_, 8);
v_transparency_6731_ = lean_ctor_get_uint8(v___x_6721_, 9);
v_univApprox_6732_ = lean_ctor_get_uint8(v___x_6721_, 11);
v_zetaUnused_6733_ = lean_ctor_get_uint8(v___x_6721_, 17);
v_canUnfoldPredicateConfig_6734_ = lean_ctor_get_uint8(v___x_6721_, 19);
v_stringLitToCtor_6735_ = lean_ctor_get_uint8(v___x_6721_, 20);
v_isSharedCheck_6765_ = !lean_is_exclusive(v___x_6721_);
if (v_isSharedCheck_6765_ == 0)
{
v___x_6737_ = v___x_6721_;
v_isShared_6738_ = v_isSharedCheck_6765_;
goto v_resetjp_6736_;
}
else
{
lean_dec(v___x_6721_);
v___x_6737_ = lean_box(0);
v_isShared_6738_ = v_isSharedCheck_6765_;
goto v_resetjp_6736_;
}
v_resetjp_6736_:
{
uint8_t v___x_6739_; uint8_t v___x_6740_; lean_object* v___x_6742_; 
v___x_6739_ = 0;
v___x_6740_ = 2;
if (v_isShared_6738_ == 0)
{
v___x_6742_ = v___x_6737_;
goto v_reusejp_6741_;
}
else
{
lean_object* v_reuseFailAlloc_6764_; 
v_reuseFailAlloc_6764_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 0, v_foApprox_6722_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 1, v_ctxApprox_6723_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 2, v_quasiPatternApprox_6724_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 3, v_constApprox_6725_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 4, v_isDefEqStuckEx_6726_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 5, v_unificationHints_6727_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 6, v_proofIrrelevance_6728_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 7, v_assignSyntheticOpaque_6729_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 8, v_offsetCnstrs_6730_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 9, v_transparency_6731_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 11, v_univApprox_6732_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 17, v_zetaUnused_6733_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 19, v_canUnfoldPredicateConfig_6734_);
lean_ctor_set_uint8(v_reuseFailAlloc_6764_, 20, v_stringLitToCtor_6735_);
v___x_6742_ = v_reuseFailAlloc_6764_;
goto v_reusejp_6741_;
}
v_reusejp_6741_:
{
uint8_t v_trackZetaDelta_6743_; lean_object* v_zetaDeltaSet_6744_; lean_object* v_lctx_6745_; lean_object* v_localInstances_6746_; lean_object* v_defEqCtx_x3f_6747_; lean_object* v_synthPendingDepth_6748_; lean_object* v_customCanUnfoldPredicate_x3f_6749_; uint8_t v_univApprox_6750_; uint8_t v_inTypeClassResolution_6751_; uint8_t v_cacheInferType_6752_; lean_object* v___x_6754_; uint8_t v_isShared_6755_; uint8_t v_isSharedCheck_6762_; 
lean_ctor_set_uint8(v___x_6742_, 10, v___x_6739_);
lean_ctor_set_uint8(v___x_6742_, 12, v_okAtHigherTransparency_6712_);
lean_ctor_set_uint8(v___x_6742_, 13, v_okAtHigherTransparency_6712_);
lean_ctor_set_uint8(v___x_6742_, 14, v___x_6740_);
lean_ctor_set_uint8(v___x_6742_, 15, v_okAtHigherTransparency_6712_);
lean_ctor_set_uint8(v___x_6742_, 16, v_okAtHigherTransparency_6712_);
lean_ctor_set_uint8(v___x_6742_, 18, v_okAtHigherTransparency_6712_);
v_trackZetaDelta_6743_ = lean_ctor_get_uint8(v___y_6715_, sizeof(void*)*7);
v_zetaDeltaSet_6744_ = lean_ctor_get(v___y_6715_, 1);
v_lctx_6745_ = lean_ctor_get(v___y_6715_, 2);
v_localInstances_6746_ = lean_ctor_get(v___y_6715_, 3);
v_defEqCtx_x3f_6747_ = lean_ctor_get(v___y_6715_, 4);
v_synthPendingDepth_6748_ = lean_ctor_get(v___y_6715_, 5);
v_customCanUnfoldPredicate_x3f_6749_ = lean_ctor_get(v___y_6715_, 6);
v_univApprox_6750_ = lean_ctor_get_uint8(v___y_6715_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6751_ = lean_ctor_get_uint8(v___y_6715_, sizeof(void*)*7 + 2);
v_cacheInferType_6752_ = lean_ctor_get_uint8(v___y_6715_, sizeof(void*)*7 + 3);
v_isSharedCheck_6762_ = !lean_is_exclusive(v___y_6715_);
if (v_isSharedCheck_6762_ == 0)
{
lean_object* v_unused_6763_; 
v_unused_6763_ = lean_ctor_get(v___y_6715_, 0);
lean_dec(v_unused_6763_);
v___x_6754_ = v___y_6715_;
v_isShared_6755_ = v_isSharedCheck_6762_;
goto v_resetjp_6753_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_6749_);
lean_inc(v_synthPendingDepth_6748_);
lean_inc(v_defEqCtx_x3f_6747_);
lean_inc(v_localInstances_6746_);
lean_inc(v_lctx_6745_);
lean_inc(v_zetaDeltaSet_6744_);
lean_dec(v___y_6715_);
v___x_6754_ = lean_box(0);
v_isShared_6755_ = v_isSharedCheck_6762_;
goto v_resetjp_6753_;
}
v_resetjp_6753_:
{
uint64_t v___x_6756_; lean_object* v___x_6757_; lean_object* v___x_6759_; 
v___x_6756_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_6742_);
v___x_6757_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_6757_, 0, v___x_6742_);
lean_ctor_set_uint64(v___x_6757_, sizeof(void*)*1, v___x_6756_);
if (v_isShared_6755_ == 0)
{
lean_ctor_set(v___x_6754_, 0, v___x_6757_);
v___x_6759_ = v___x_6754_;
goto v_reusejp_6758_;
}
else
{
lean_object* v_reuseFailAlloc_6761_; 
v_reuseFailAlloc_6761_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_6761_, 0, v___x_6757_);
lean_ctor_set(v_reuseFailAlloc_6761_, 1, v_zetaDeltaSet_6744_);
lean_ctor_set(v_reuseFailAlloc_6761_, 2, v_lctx_6745_);
lean_ctor_set(v_reuseFailAlloc_6761_, 3, v_localInstances_6746_);
lean_ctor_set(v_reuseFailAlloc_6761_, 4, v_defEqCtx_x3f_6747_);
lean_ctor_set(v_reuseFailAlloc_6761_, 5, v_synthPendingDepth_6748_);
lean_ctor_set(v_reuseFailAlloc_6761_, 6, v_customCanUnfoldPredicate_x3f_6749_);
lean_ctor_set_uint8(v_reuseFailAlloc_6761_, sizeof(void*)*7, v_trackZetaDelta_6743_);
lean_ctor_set_uint8(v_reuseFailAlloc_6761_, sizeof(void*)*7 + 1, v_univApprox_6750_);
lean_ctor_set_uint8(v_reuseFailAlloc_6761_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6751_);
lean_ctor_set_uint8(v_reuseFailAlloc_6761_, sizeof(void*)*7 + 3, v_cacheInferType_6752_);
v___x_6759_ = v_reuseFailAlloc_6761_;
goto v_reusejp_6758_;
}
v_reusejp_6758_:
{
lean_object* v___x_6760_; 
v___x_6760_ = l_Lean_Meta_instantiateForall(v_vType_6713_, v_xs_6714_, v___x_6759_, v___y_6716_, v___y_6717_, v___y_6718_);
lean_dec_ref(v___x_6759_);
return v___x_6760_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__2___boxed(lean_object* v_okAtHigherTransparency_6781_, lean_object* v_vType_6782_, lean_object* v_xs_6783_, lean_object* v___y_6784_, lean_object* v___y_6785_, lean_object* v___y_6786_, lean_object* v___y_6787_, lean_object* v___y_6788_){
_start:
{
uint8_t v_okAtHigherTransparency_boxed_6789_; lean_object* v_res_6790_; 
v_okAtHigherTransparency_boxed_6789_ = lean_unbox(v_okAtHigherTransparency_6781_);
v_res_6790_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__2(v_okAtHigherTransparency_boxed_6789_, v_vType_6782_, v_xs_6783_, v___y_6784_, v___y_6785_, v___y_6786_, v___y_6787_);
lean_dec(v___y_6787_);
lean_dec_ref(v___y_6786_);
lean_dec(v___y_6785_);
lean_dec_ref(v_xs_6783_);
return v_res_6790_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__3(uint8_t v_okAtHigherTransparency_6791_, lean_object* v_defEq_6792_, lean_object* v_vType_6793_, lean_object* v_xs_6794_, lean_object* v_body_6795_, lean_object* v___y_6796_, lean_object* v___y_6797_, lean_object* v___y_6798_, lean_object* v___y_6799_){
_start:
{
lean_object* v___y_6802_; lean_object* v___y_6820_; lean_object* v___x_6849_; uint8_t v_transparency_6850_; uint8_t v___x_6851_; uint8_t v___x_6852_; 
v___x_6849_ = l_Lean_Meta_Context_config(v___y_6796_);
v_transparency_6850_ = lean_ctor_get_uint8(v___x_6849_, 9);
lean_dec_ref(v___x_6849_);
v___x_6851_ = 1;
v___x_6852_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_6850_, v___x_6851_);
if (v___x_6852_ == 0)
{
lean_object* v___x_6853_; 
lean_inc_ref(v___y_6796_);
v___x_6853_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__2(v_okAtHigherTransparency_6791_, v_vType_6793_, v_xs_6794_, v___y_6796_, v___y_6797_, v___y_6798_, v___y_6799_);
v___y_6820_ = v___x_6853_;
goto v___jp_6819_;
}
else
{
lean_object* v_keyedConfig_6854_; uint8_t v_trackZetaDelta_6855_; lean_object* v_zetaDeltaSet_6856_; lean_object* v_lctx_6857_; lean_object* v_localInstances_6858_; lean_object* v_defEqCtx_x3f_6859_; lean_object* v_synthPendingDepth_6860_; lean_object* v_customCanUnfoldPredicate_x3f_6861_; uint8_t v_univApprox_6862_; uint8_t v_inTypeClassResolution_6863_; uint8_t v_cacheInferType_6864_; lean_object* v___x_6865_; lean_object* v___x_6866_; lean_object* v___x_6867_; 
v_keyedConfig_6854_ = lean_ctor_get(v___y_6796_, 0);
v_trackZetaDelta_6855_ = lean_ctor_get_uint8(v___y_6796_, sizeof(void*)*7);
v_zetaDeltaSet_6856_ = lean_ctor_get(v___y_6796_, 1);
v_lctx_6857_ = lean_ctor_get(v___y_6796_, 2);
v_localInstances_6858_ = lean_ctor_get(v___y_6796_, 3);
v_defEqCtx_x3f_6859_ = lean_ctor_get(v___y_6796_, 4);
v_synthPendingDepth_6860_ = lean_ctor_get(v___y_6796_, 5);
v_customCanUnfoldPredicate_x3f_6861_ = lean_ctor_get(v___y_6796_, 6);
v_univApprox_6862_ = lean_ctor_get_uint8(v___y_6796_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6863_ = lean_ctor_get_uint8(v___y_6796_, sizeof(void*)*7 + 2);
v_cacheInferType_6864_ = lean_ctor_get_uint8(v___y_6796_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_6854_);
v___x_6865_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_6851_, v_keyedConfig_6854_);
lean_inc(v_customCanUnfoldPredicate_x3f_6861_);
lean_inc(v_synthPendingDepth_6860_);
lean_inc(v_defEqCtx_x3f_6859_);
lean_inc_ref(v_localInstances_6858_);
lean_inc_ref(v_lctx_6857_);
lean_inc(v_zetaDeltaSet_6856_);
v___x_6866_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6866_, 0, v___x_6865_);
lean_ctor_set(v___x_6866_, 1, v_zetaDeltaSet_6856_);
lean_ctor_set(v___x_6866_, 2, v_lctx_6857_);
lean_ctor_set(v___x_6866_, 3, v_localInstances_6858_);
lean_ctor_set(v___x_6866_, 4, v_defEqCtx_x3f_6859_);
lean_ctor_set(v___x_6866_, 5, v_synthPendingDepth_6860_);
lean_ctor_set(v___x_6866_, 6, v_customCanUnfoldPredicate_x3f_6861_);
lean_ctor_set_uint8(v___x_6866_, sizeof(void*)*7, v_trackZetaDelta_6855_);
lean_ctor_set_uint8(v___x_6866_, sizeof(void*)*7 + 1, v_univApprox_6862_);
lean_ctor_set_uint8(v___x_6866_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6863_);
lean_ctor_set_uint8(v___x_6866_, sizeof(void*)*7 + 3, v_cacheInferType_6864_);
v___x_6867_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__2(v_okAtHigherTransparency_6791_, v_vType_6793_, v_xs_6794_, v___x_6866_, v___y_6797_, v___y_6798_, v___y_6799_);
v___y_6820_ = v___x_6867_;
goto v___jp_6819_;
}
v___jp_6801_:
{
if (lean_obj_tag(v___y_6802_) == 0)
{
lean_object* v_a_6803_; lean_object* v___x_6805_; uint8_t v_isShared_6806_; uint8_t v_isSharedCheck_6810_; 
v_a_6803_ = lean_ctor_get(v___y_6802_, 0);
v_isSharedCheck_6810_ = !lean_is_exclusive(v___y_6802_);
if (v_isSharedCheck_6810_ == 0)
{
v___x_6805_ = v___y_6802_;
v_isShared_6806_ = v_isSharedCheck_6810_;
goto v_resetjp_6804_;
}
else
{
lean_inc(v_a_6803_);
lean_dec(v___y_6802_);
v___x_6805_ = lean_box(0);
v_isShared_6806_ = v_isSharedCheck_6810_;
goto v_resetjp_6804_;
}
v_resetjp_6804_:
{
lean_object* v___x_6808_; 
if (v_isShared_6806_ == 0)
{
v___x_6808_ = v___x_6805_;
goto v_reusejp_6807_;
}
else
{
lean_object* v_reuseFailAlloc_6809_; 
v_reuseFailAlloc_6809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6809_, 0, v_a_6803_);
v___x_6808_ = v_reuseFailAlloc_6809_;
goto v_reusejp_6807_;
}
v_reusejp_6807_:
{
return v___x_6808_;
}
}
}
else
{
lean_object* v_a_6811_; lean_object* v___x_6813_; uint8_t v_isShared_6814_; uint8_t v_isSharedCheck_6818_; 
v_a_6811_ = lean_ctor_get(v___y_6802_, 0);
v_isSharedCheck_6818_ = !lean_is_exclusive(v___y_6802_);
if (v_isSharedCheck_6818_ == 0)
{
v___x_6813_ = v___y_6802_;
v_isShared_6814_ = v_isSharedCheck_6818_;
goto v_resetjp_6812_;
}
else
{
lean_inc(v_a_6811_);
lean_dec(v___y_6802_);
v___x_6813_ = lean_box(0);
v_isShared_6814_ = v_isSharedCheck_6818_;
goto v_resetjp_6812_;
}
v_resetjp_6812_:
{
lean_object* v___x_6816_; 
if (v_isShared_6814_ == 0)
{
v___x_6816_ = v___x_6813_;
goto v_reusejp_6815_;
}
else
{
lean_object* v_reuseFailAlloc_6817_; 
v_reuseFailAlloc_6817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6817_, 0, v_a_6811_);
v___x_6816_ = v_reuseFailAlloc_6817_;
goto v_reusejp_6815_;
}
v_reusejp_6815_:
{
return v___x_6816_;
}
}
}
}
v___jp_6819_:
{
if (lean_obj_tag(v___y_6820_) == 0)
{
lean_object* v_a_6821_; lean_object* v___x_6822_; uint8_t v_transparency_6823_; uint8_t v___x_6824_; uint8_t v___x_6825_; 
v_a_6821_ = lean_ctor_get(v___y_6820_, 0);
lean_inc(v_a_6821_);
lean_dec_ref_known(v___y_6820_, 1);
v___x_6822_ = l_Lean_Meta_Context_config(v___y_6796_);
v_transparency_6823_ = lean_ctor_get_uint8(v___x_6822_, 9);
lean_dec_ref(v___x_6822_);
v___x_6824_ = 3;
v___x_6825_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_6823_, v___x_6824_);
if (v___x_6825_ == 0)
{
lean_object* v_keyedConfig_6826_; uint8_t v_trackZetaDelta_6827_; lean_object* v_zetaDeltaSet_6828_; lean_object* v_lctx_6829_; lean_object* v_localInstances_6830_; lean_object* v_defEqCtx_x3f_6831_; lean_object* v_synthPendingDepth_6832_; lean_object* v_customCanUnfoldPredicate_x3f_6833_; uint8_t v_univApprox_6834_; uint8_t v_inTypeClassResolution_6835_; uint8_t v_cacheInferType_6836_; lean_object* v___x_6837_; lean_object* v___x_6838_; lean_object* v___x_6839_; 
v_keyedConfig_6826_ = lean_ctor_get(v___y_6796_, 0);
v_trackZetaDelta_6827_ = lean_ctor_get_uint8(v___y_6796_, sizeof(void*)*7);
v_zetaDeltaSet_6828_ = lean_ctor_get(v___y_6796_, 1);
v_lctx_6829_ = lean_ctor_get(v___y_6796_, 2);
v_localInstances_6830_ = lean_ctor_get(v___y_6796_, 3);
v_defEqCtx_x3f_6831_ = lean_ctor_get(v___y_6796_, 4);
v_synthPendingDepth_6832_ = lean_ctor_get(v___y_6796_, 5);
v_customCanUnfoldPredicate_x3f_6833_ = lean_ctor_get(v___y_6796_, 6);
v_univApprox_6834_ = lean_ctor_get_uint8(v___y_6796_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6835_ = lean_ctor_get_uint8(v___y_6796_, sizeof(void*)*7 + 2);
v_cacheInferType_6836_ = lean_ctor_get_uint8(v___y_6796_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_6826_);
v___x_6837_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_6824_, v_keyedConfig_6826_);
lean_inc(v_customCanUnfoldPredicate_x3f_6833_);
lean_inc(v_synthPendingDepth_6832_);
lean_inc(v_defEqCtx_x3f_6831_);
lean_inc_ref(v_localInstances_6830_);
lean_inc_ref(v_lctx_6829_);
lean_inc(v_zetaDeltaSet_6828_);
v___x_6838_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_6838_, 0, v___x_6837_);
lean_ctor_set(v___x_6838_, 1, v_zetaDeltaSet_6828_);
lean_ctor_set(v___x_6838_, 2, v_lctx_6829_);
lean_ctor_set(v___x_6838_, 3, v_localInstances_6830_);
lean_ctor_set(v___x_6838_, 4, v_defEqCtx_x3f_6831_);
lean_ctor_set(v___x_6838_, 5, v_synthPendingDepth_6832_);
lean_ctor_set(v___x_6838_, 6, v_customCanUnfoldPredicate_x3f_6833_);
lean_ctor_set_uint8(v___x_6838_, sizeof(void*)*7, v_trackZetaDelta_6827_);
lean_ctor_set_uint8(v___x_6838_, sizeof(void*)*7 + 1, v_univApprox_6834_);
lean_ctor_set_uint8(v___x_6838_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6835_);
lean_ctor_set_uint8(v___x_6838_, sizeof(void*)*7 + 3, v_cacheInferType_6836_);
lean_inc(v___y_6799_);
lean_inc_ref(v___y_6798_);
lean_inc(v___y_6797_);
v___x_6839_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__1(v_okAtHigherTransparency_6791_, v_defEq_6792_, v_body_6795_, v_a_6821_, v___x_6838_, v___y_6797_, v___y_6798_, v___y_6799_);
v___y_6802_ = v___x_6839_;
goto v___jp_6801_;
}
else
{
lean_object* v___x_6840_; 
lean_inc(v___y_6799_);
lean_inc_ref(v___y_6798_);
lean_inc(v___y_6797_);
lean_inc_ref(v___y_6796_);
v___x_6840_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__1(v_okAtHigherTransparency_6791_, v_defEq_6792_, v_body_6795_, v_a_6821_, v___y_6796_, v___y_6797_, v___y_6798_, v___y_6799_);
v___y_6802_ = v___x_6840_;
goto v___jp_6801_;
}
}
else
{
lean_object* v_a_6841_; lean_object* v___x_6843_; uint8_t v_isShared_6844_; uint8_t v_isSharedCheck_6848_; 
lean_dec_ref(v_body_6795_);
lean_dec_ref(v_defEq_6792_);
v_a_6841_ = lean_ctor_get(v___y_6820_, 0);
v_isSharedCheck_6848_ = !lean_is_exclusive(v___y_6820_);
if (v_isSharedCheck_6848_ == 0)
{
v___x_6843_ = v___y_6820_;
v_isShared_6844_ = v_isSharedCheck_6848_;
goto v_resetjp_6842_;
}
else
{
lean_inc(v_a_6841_);
lean_dec(v___y_6820_);
v___x_6843_ = lean_box(0);
v_isShared_6844_ = v_isSharedCheck_6848_;
goto v_resetjp_6842_;
}
v_resetjp_6842_:
{
lean_object* v___x_6846_; 
if (v_isShared_6844_ == 0)
{
v___x_6846_ = v___x_6843_;
goto v_reusejp_6845_;
}
else
{
lean_object* v_reuseFailAlloc_6847_; 
v_reuseFailAlloc_6847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_6847_, 0, v_a_6841_);
v___x_6846_ = v_reuseFailAlloc_6847_;
goto v_reusejp_6845_;
}
v_reusejp_6845_:
{
return v___x_6846_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__3___boxed(lean_object* v_okAtHigherTransparency_6868_, lean_object* v_defEq_6869_, lean_object* v_vType_6870_, lean_object* v_xs_6871_, lean_object* v_body_6872_, lean_object* v___y_6873_, lean_object* v___y_6874_, lean_object* v___y_6875_, lean_object* v___y_6876_, lean_object* v___y_6877_){
_start:
{
uint8_t v_okAtHigherTransparency_boxed_6878_; lean_object* v_res_6879_; 
v_okAtHigherTransparency_boxed_6878_ = lean_unbox(v_okAtHigherTransparency_6868_);
v_res_6879_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__3(v_okAtHigherTransparency_boxed_6878_, v_defEq_6869_, v_vType_6870_, v_xs_6871_, v_body_6872_, v___y_6873_, v___y_6874_, v___y_6875_, v___y_6876_);
lean_dec(v___y_6876_);
lean_dec_ref(v___y_6875_);
lean_dec(v___y_6874_);
lean_dec_ref(v___y_6873_);
lean_dec_ref(v_xs_6871_);
return v_res_6879_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__4(uint8_t v___x_6880_, lean_object* v_defEq_6881_, lean_object* v_expectedType_6882_, lean_object* v_vType_6883_, lean_object* v___y_6884_, lean_object* v___y_6885_, lean_object* v___y_6886_, lean_object* v___y_6887_){
_start:
{
lean_object* v___x_6935_; uint8_t v_beta_6936_; 
v___x_6935_ = l_Lean_Meta_Context_config(v___y_6884_);
v_beta_6936_ = lean_ctor_get_uint8(v___x_6935_, 13);
if (v_beta_6936_ == 0)
{
lean_dec_ref(v___x_6935_);
goto v___jp_6889_;
}
else
{
uint8_t v_iota_6937_; 
v_iota_6937_ = lean_ctor_get_uint8(v___x_6935_, 12);
if (v_iota_6937_ == 0)
{
lean_dec_ref(v___x_6935_);
goto v___jp_6889_;
}
else
{
uint8_t v_zeta_6938_; 
v_zeta_6938_ = lean_ctor_get_uint8(v___x_6935_, 15);
if (v_zeta_6938_ == 0)
{
lean_dec_ref(v___x_6935_);
goto v___jp_6889_;
}
else
{
uint8_t v_zetaHave_6939_; 
v_zetaHave_6939_ = lean_ctor_get_uint8(v___x_6935_, 18);
if (v_zetaHave_6939_ == 0)
{
lean_dec_ref(v___x_6935_);
goto v___jp_6889_;
}
else
{
uint8_t v_zetaDelta_6940_; 
v_zetaDelta_6940_ = lean_ctor_get_uint8(v___x_6935_, 16);
if (v_zetaDelta_6940_ == 0)
{
lean_dec_ref(v___x_6935_);
goto v___jp_6889_;
}
else
{
uint8_t v_etaStruct_6941_; uint8_t v_proj_6942_; lean_object* v___x_6943_; lean_object* v___x_6944_; lean_object* v___x_6945_; uint8_t v___x_6946_; 
v_etaStruct_6941_ = lean_ctor_get_uint8(v___x_6935_, 10);
v_proj_6942_ = lean_ctor_get_uint8(v___x_6935_, 14);
lean_dec_ref(v___x_6935_);
v___x_6943_ = lean_box(v_proj_6942_);
v___x_6944_ = lean_obj_tag_nat(v___x_6943_);
lean_dec(v___x_6943_);
v___x_6945_ = lean_unsigned_to_nat(2u);
v___x_6946_ = lean_nat_dec_eq(v___x_6944_, v___x_6945_);
if (v___x_6946_ == 0)
{
goto v___jp_6889_;
}
else
{
uint8_t v___x_6947_; uint8_t v___x_6948_; 
v___x_6947_ = 0;
v___x_6948_ = l_Lean_Meta_instBEqEtaStructMode_beq(v_etaStruct_6941_, v___x_6947_);
if (v___x_6948_ == 0)
{
goto v___jp_6889_;
}
else
{
lean_object* v___x_6949_; 
v___x_6949_ = lean_apply_7(v_defEq_6881_, v_expectedType_6882_, v_vType_6883_, v___y_6884_, v___y_6885_, v___y_6886_, v___y_6887_, lean_box(0));
return v___x_6949_;
}
}
}
}
}
}
}
v___jp_6889_:
{
lean_object* v___x_6890_; uint8_t v_foApprox_6891_; uint8_t v_ctxApprox_6892_; uint8_t v_quasiPatternApprox_6893_; uint8_t v_constApprox_6894_; uint8_t v_isDefEqStuckEx_6895_; uint8_t v_unificationHints_6896_; uint8_t v_proofIrrelevance_6897_; uint8_t v_assignSyntheticOpaque_6898_; uint8_t v_offsetCnstrs_6899_; uint8_t v_transparency_6900_; uint8_t v_univApprox_6901_; uint8_t v_zetaUnused_6902_; uint8_t v_canUnfoldPredicateConfig_6903_; uint8_t v_stringLitToCtor_6904_; lean_object* v___x_6906_; uint8_t v_isShared_6907_; uint8_t v_isSharedCheck_6934_; 
v___x_6890_ = l_Lean_Meta_Context_config(v___y_6884_);
v_foApprox_6891_ = lean_ctor_get_uint8(v___x_6890_, 0);
v_ctxApprox_6892_ = lean_ctor_get_uint8(v___x_6890_, 1);
v_quasiPatternApprox_6893_ = lean_ctor_get_uint8(v___x_6890_, 2);
v_constApprox_6894_ = lean_ctor_get_uint8(v___x_6890_, 3);
v_isDefEqStuckEx_6895_ = lean_ctor_get_uint8(v___x_6890_, 4);
v_unificationHints_6896_ = lean_ctor_get_uint8(v___x_6890_, 5);
v_proofIrrelevance_6897_ = lean_ctor_get_uint8(v___x_6890_, 6);
v_assignSyntheticOpaque_6898_ = lean_ctor_get_uint8(v___x_6890_, 7);
v_offsetCnstrs_6899_ = lean_ctor_get_uint8(v___x_6890_, 8);
v_transparency_6900_ = lean_ctor_get_uint8(v___x_6890_, 9);
v_univApprox_6901_ = lean_ctor_get_uint8(v___x_6890_, 11);
v_zetaUnused_6902_ = lean_ctor_get_uint8(v___x_6890_, 17);
v_canUnfoldPredicateConfig_6903_ = lean_ctor_get_uint8(v___x_6890_, 19);
v_stringLitToCtor_6904_ = lean_ctor_get_uint8(v___x_6890_, 20);
v_isSharedCheck_6934_ = !lean_is_exclusive(v___x_6890_);
if (v_isSharedCheck_6934_ == 0)
{
v___x_6906_ = v___x_6890_;
v_isShared_6907_ = v_isSharedCheck_6934_;
goto v_resetjp_6905_;
}
else
{
lean_dec(v___x_6890_);
v___x_6906_ = lean_box(0);
v_isShared_6907_ = v_isSharedCheck_6934_;
goto v_resetjp_6905_;
}
v_resetjp_6905_:
{
uint8_t v___x_6908_; uint8_t v___x_6909_; lean_object* v___x_6911_; 
v___x_6908_ = 0;
v___x_6909_ = 2;
if (v_isShared_6907_ == 0)
{
v___x_6911_ = v___x_6906_;
goto v_reusejp_6910_;
}
else
{
lean_object* v_reuseFailAlloc_6933_; 
v_reuseFailAlloc_6933_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 0, v_foApprox_6891_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 1, v_ctxApprox_6892_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 2, v_quasiPatternApprox_6893_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 3, v_constApprox_6894_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 4, v_isDefEqStuckEx_6895_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 5, v_unificationHints_6896_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 6, v_proofIrrelevance_6897_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 7, v_assignSyntheticOpaque_6898_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 8, v_offsetCnstrs_6899_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 9, v_transparency_6900_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 11, v_univApprox_6901_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 17, v_zetaUnused_6902_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 19, v_canUnfoldPredicateConfig_6903_);
lean_ctor_set_uint8(v_reuseFailAlloc_6933_, 20, v_stringLitToCtor_6904_);
v___x_6911_ = v_reuseFailAlloc_6933_;
goto v_reusejp_6910_;
}
v_reusejp_6910_:
{
uint8_t v_trackZetaDelta_6912_; lean_object* v_zetaDeltaSet_6913_; lean_object* v_lctx_6914_; lean_object* v_localInstances_6915_; lean_object* v_defEqCtx_x3f_6916_; lean_object* v_synthPendingDepth_6917_; lean_object* v_customCanUnfoldPredicate_x3f_6918_; uint8_t v_univApprox_6919_; uint8_t v_inTypeClassResolution_6920_; uint8_t v_cacheInferType_6921_; lean_object* v___x_6923_; uint8_t v_isShared_6924_; uint8_t v_isSharedCheck_6931_; 
lean_ctor_set_uint8(v___x_6911_, 10, v___x_6908_);
lean_ctor_set_uint8(v___x_6911_, 12, v___x_6880_);
lean_ctor_set_uint8(v___x_6911_, 13, v___x_6880_);
lean_ctor_set_uint8(v___x_6911_, 14, v___x_6909_);
lean_ctor_set_uint8(v___x_6911_, 15, v___x_6880_);
lean_ctor_set_uint8(v___x_6911_, 16, v___x_6880_);
lean_ctor_set_uint8(v___x_6911_, 18, v___x_6880_);
v_trackZetaDelta_6912_ = lean_ctor_get_uint8(v___y_6884_, sizeof(void*)*7);
v_zetaDeltaSet_6913_ = lean_ctor_get(v___y_6884_, 1);
v_lctx_6914_ = lean_ctor_get(v___y_6884_, 2);
v_localInstances_6915_ = lean_ctor_get(v___y_6884_, 3);
v_defEqCtx_x3f_6916_ = lean_ctor_get(v___y_6884_, 4);
v_synthPendingDepth_6917_ = lean_ctor_get(v___y_6884_, 5);
v_customCanUnfoldPredicate_x3f_6918_ = lean_ctor_get(v___y_6884_, 6);
v_univApprox_6919_ = lean_ctor_get_uint8(v___y_6884_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_6920_ = lean_ctor_get_uint8(v___y_6884_, sizeof(void*)*7 + 2);
v_cacheInferType_6921_ = lean_ctor_get_uint8(v___y_6884_, sizeof(void*)*7 + 3);
v_isSharedCheck_6931_ = !lean_is_exclusive(v___y_6884_);
if (v_isSharedCheck_6931_ == 0)
{
lean_object* v_unused_6932_; 
v_unused_6932_ = lean_ctor_get(v___y_6884_, 0);
lean_dec(v_unused_6932_);
v___x_6923_ = v___y_6884_;
v_isShared_6924_ = v_isSharedCheck_6931_;
goto v_resetjp_6922_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_6918_);
lean_inc(v_synthPendingDepth_6917_);
lean_inc(v_defEqCtx_x3f_6916_);
lean_inc(v_localInstances_6915_);
lean_inc(v_lctx_6914_);
lean_inc(v_zetaDeltaSet_6913_);
lean_dec(v___y_6884_);
v___x_6923_ = lean_box(0);
v_isShared_6924_ = v_isSharedCheck_6931_;
goto v_resetjp_6922_;
}
v_resetjp_6922_:
{
uint64_t v___x_6925_; lean_object* v___x_6926_; lean_object* v___x_6928_; 
v___x_6925_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_6911_);
v___x_6926_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_6926_, 0, v___x_6911_);
lean_ctor_set_uint64(v___x_6926_, sizeof(void*)*1, v___x_6925_);
if (v_isShared_6924_ == 0)
{
lean_ctor_set(v___x_6923_, 0, v___x_6926_);
v___x_6928_ = v___x_6923_;
goto v_reusejp_6927_;
}
else
{
lean_object* v_reuseFailAlloc_6930_; 
v_reuseFailAlloc_6930_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_6930_, 0, v___x_6926_);
lean_ctor_set(v_reuseFailAlloc_6930_, 1, v_zetaDeltaSet_6913_);
lean_ctor_set(v_reuseFailAlloc_6930_, 2, v_lctx_6914_);
lean_ctor_set(v_reuseFailAlloc_6930_, 3, v_localInstances_6915_);
lean_ctor_set(v_reuseFailAlloc_6930_, 4, v_defEqCtx_x3f_6916_);
lean_ctor_set(v_reuseFailAlloc_6930_, 5, v_synthPendingDepth_6917_);
lean_ctor_set(v_reuseFailAlloc_6930_, 6, v_customCanUnfoldPredicate_x3f_6918_);
lean_ctor_set_uint8(v_reuseFailAlloc_6930_, sizeof(void*)*7, v_trackZetaDelta_6912_);
lean_ctor_set_uint8(v_reuseFailAlloc_6930_, sizeof(void*)*7 + 1, v_univApprox_6919_);
lean_ctor_set_uint8(v_reuseFailAlloc_6930_, sizeof(void*)*7 + 2, v_inTypeClassResolution_6920_);
lean_ctor_set_uint8(v_reuseFailAlloc_6930_, sizeof(void*)*7 + 3, v_cacheInferType_6921_);
v___x_6928_ = v_reuseFailAlloc_6930_;
goto v_reusejp_6927_;
}
v_reusejp_6927_:
{
lean_object* v___x_6929_; 
v___x_6929_ = lean_apply_7(v_defEq_6881_, v_expectedType_6882_, v_vType_6883_, v___x_6928_, v___y_6885_, v___y_6886_, v___y_6887_, lean_box(0));
return v___x_6929_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__4___boxed(lean_object* v___x_6950_, lean_object* v_defEq_6951_, lean_object* v_expectedType_6952_, lean_object* v_vType_6953_, lean_object* v___y_6954_, lean_object* v___y_6955_, lean_object* v___y_6956_, lean_object* v___y_6957_, lean_object* v___y_6958_){
_start:
{
uint8_t v___x_5055__boxed_6959_; lean_object* v_res_6960_; 
v___x_5055__boxed_6959_ = lean_unbox(v___x_6950_);
v_res_6960_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__4(v___x_5055__boxed_6959_, v_defEq_6951_, v_expectedType_6952_, v_vType_6953_, v___y_6954_, v___y_6955_, v___y_6956_, v___y_6957_);
return v_res_6960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__5(uint8_t v___x_6961_, lean_object* v_defEq_6962_, lean_object* v_expectedType_6963_, lean_object* v_vType_6964_, lean_object* v___y_6965_, lean_object* v___y_6966_, lean_object* v___y_6967_, lean_object* v___y_6968_){
_start:
{
lean_object* v___x_7016_; uint8_t v_beta_7017_; 
v___x_7016_ = l_Lean_Meta_Context_config(v___y_6965_);
v_beta_7017_ = lean_ctor_get_uint8(v___x_7016_, 13);
if (v_beta_7017_ == 0)
{
lean_dec_ref(v___x_7016_);
goto v___jp_6970_;
}
else
{
uint8_t v_iota_7018_; 
v_iota_7018_ = lean_ctor_get_uint8(v___x_7016_, 12);
if (v_iota_7018_ == 0)
{
lean_dec_ref(v___x_7016_);
goto v___jp_6970_;
}
else
{
uint8_t v_zeta_7019_; 
v_zeta_7019_ = lean_ctor_get_uint8(v___x_7016_, 15);
if (v_zeta_7019_ == 0)
{
lean_dec_ref(v___x_7016_);
goto v___jp_6970_;
}
else
{
uint8_t v_zetaHave_7020_; 
v_zetaHave_7020_ = lean_ctor_get_uint8(v___x_7016_, 18);
if (v_zetaHave_7020_ == 0)
{
lean_dec_ref(v___x_7016_);
goto v___jp_6970_;
}
else
{
uint8_t v_zetaDelta_7021_; 
v_zetaDelta_7021_ = lean_ctor_get_uint8(v___x_7016_, 16);
if (v_zetaDelta_7021_ == 0)
{
lean_dec_ref(v___x_7016_);
goto v___jp_6970_;
}
else
{
uint8_t v_proj_7022_; lean_object* v___x_7023_; lean_object* v___x_7024_; lean_object* v___x_7025_; uint8_t v___x_7026_; 
v_proj_7022_ = lean_ctor_get_uint8(v___x_7016_, 14);
lean_dec_ref(v___x_7016_);
v___x_7023_ = lean_box(v_proj_7022_);
v___x_7024_ = lean_obj_tag_nat(v___x_7023_);
lean_dec(v___x_7023_);
v___x_7025_ = lean_unsigned_to_nat(2u);
v___x_7026_ = lean_nat_dec_eq(v___x_7024_, v___x_7025_);
if (v___x_7026_ == 0)
{
goto v___jp_6970_;
}
else
{
lean_object* v___x_7027_; 
v___x_7027_ = lean_apply_7(v_defEq_6962_, v_expectedType_6963_, v_vType_6964_, v___y_6965_, v___y_6966_, v___y_6967_, v___y_6968_, lean_box(0));
return v___x_7027_;
}
}
}
}
}
}
v___jp_6970_:
{
lean_object* v___x_6971_; uint8_t v_foApprox_6972_; uint8_t v_ctxApprox_6973_; uint8_t v_quasiPatternApprox_6974_; uint8_t v_constApprox_6975_; uint8_t v_isDefEqStuckEx_6976_; uint8_t v_unificationHints_6977_; uint8_t v_proofIrrelevance_6978_; uint8_t v_assignSyntheticOpaque_6979_; uint8_t v_offsetCnstrs_6980_; uint8_t v_transparency_6981_; uint8_t v_etaStruct_6982_; uint8_t v_univApprox_6983_; uint8_t v_zetaUnused_6984_; uint8_t v_canUnfoldPredicateConfig_6985_; uint8_t v_stringLitToCtor_6986_; lean_object* v___x_6988_; uint8_t v_isShared_6989_; uint8_t v_isSharedCheck_7015_; 
v___x_6971_ = l_Lean_Meta_Context_config(v___y_6965_);
v_foApprox_6972_ = lean_ctor_get_uint8(v___x_6971_, 0);
v_ctxApprox_6973_ = lean_ctor_get_uint8(v___x_6971_, 1);
v_quasiPatternApprox_6974_ = lean_ctor_get_uint8(v___x_6971_, 2);
v_constApprox_6975_ = lean_ctor_get_uint8(v___x_6971_, 3);
v_isDefEqStuckEx_6976_ = lean_ctor_get_uint8(v___x_6971_, 4);
v_unificationHints_6977_ = lean_ctor_get_uint8(v___x_6971_, 5);
v_proofIrrelevance_6978_ = lean_ctor_get_uint8(v___x_6971_, 6);
v_assignSyntheticOpaque_6979_ = lean_ctor_get_uint8(v___x_6971_, 7);
v_offsetCnstrs_6980_ = lean_ctor_get_uint8(v___x_6971_, 8);
v_transparency_6981_ = lean_ctor_get_uint8(v___x_6971_, 9);
v_etaStruct_6982_ = lean_ctor_get_uint8(v___x_6971_, 10);
v_univApprox_6983_ = lean_ctor_get_uint8(v___x_6971_, 11);
v_zetaUnused_6984_ = lean_ctor_get_uint8(v___x_6971_, 17);
v_canUnfoldPredicateConfig_6985_ = lean_ctor_get_uint8(v___x_6971_, 19);
v_stringLitToCtor_6986_ = lean_ctor_get_uint8(v___x_6971_, 20);
v_isSharedCheck_7015_ = !lean_is_exclusive(v___x_6971_);
if (v_isSharedCheck_7015_ == 0)
{
v___x_6988_ = v___x_6971_;
v_isShared_6989_ = v_isSharedCheck_7015_;
goto v_resetjp_6987_;
}
else
{
lean_dec(v___x_6971_);
v___x_6988_ = lean_box(0);
v_isShared_6989_ = v_isSharedCheck_7015_;
goto v_resetjp_6987_;
}
v_resetjp_6987_:
{
uint8_t v___x_6990_; lean_object* v___x_6992_; 
v___x_6990_ = 2;
if (v_isShared_6989_ == 0)
{
v___x_6992_ = v___x_6988_;
goto v_reusejp_6991_;
}
else
{
lean_object* v_reuseFailAlloc_7014_; 
v_reuseFailAlloc_7014_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 0, v_foApprox_6972_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 1, v_ctxApprox_6973_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 2, v_quasiPatternApprox_6974_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 3, v_constApprox_6975_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 4, v_isDefEqStuckEx_6976_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 5, v_unificationHints_6977_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 6, v_proofIrrelevance_6978_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 7, v_assignSyntheticOpaque_6979_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 8, v_offsetCnstrs_6980_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 9, v_transparency_6981_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 10, v_etaStruct_6982_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 11, v_univApprox_6983_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 17, v_zetaUnused_6984_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 19, v_canUnfoldPredicateConfig_6985_);
lean_ctor_set_uint8(v_reuseFailAlloc_7014_, 20, v_stringLitToCtor_6986_);
v___x_6992_ = v_reuseFailAlloc_7014_;
goto v_reusejp_6991_;
}
v_reusejp_6991_:
{
uint8_t v_trackZetaDelta_6993_; lean_object* v_zetaDeltaSet_6994_; lean_object* v_lctx_6995_; lean_object* v_localInstances_6996_; lean_object* v_defEqCtx_x3f_6997_; lean_object* v_synthPendingDepth_6998_; lean_object* v_customCanUnfoldPredicate_x3f_6999_; uint8_t v_univApprox_7000_; uint8_t v_inTypeClassResolution_7001_; uint8_t v_cacheInferType_7002_; lean_object* v___x_7004_; uint8_t v_isShared_7005_; uint8_t v_isSharedCheck_7012_; 
lean_ctor_set_uint8(v___x_6992_, 12, v___x_6961_);
lean_ctor_set_uint8(v___x_6992_, 13, v___x_6961_);
lean_ctor_set_uint8(v___x_6992_, 14, v___x_6990_);
lean_ctor_set_uint8(v___x_6992_, 15, v___x_6961_);
lean_ctor_set_uint8(v___x_6992_, 16, v___x_6961_);
lean_ctor_set_uint8(v___x_6992_, 18, v___x_6961_);
v_trackZetaDelta_6993_ = lean_ctor_get_uint8(v___y_6965_, sizeof(void*)*7);
v_zetaDeltaSet_6994_ = lean_ctor_get(v___y_6965_, 1);
v_lctx_6995_ = lean_ctor_get(v___y_6965_, 2);
v_localInstances_6996_ = lean_ctor_get(v___y_6965_, 3);
v_defEqCtx_x3f_6997_ = lean_ctor_get(v___y_6965_, 4);
v_synthPendingDepth_6998_ = lean_ctor_get(v___y_6965_, 5);
v_customCanUnfoldPredicate_x3f_6999_ = lean_ctor_get(v___y_6965_, 6);
v_univApprox_7000_ = lean_ctor_get_uint8(v___y_6965_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_7001_ = lean_ctor_get_uint8(v___y_6965_, sizeof(void*)*7 + 2);
v_cacheInferType_7002_ = lean_ctor_get_uint8(v___y_6965_, sizeof(void*)*7 + 3);
v_isSharedCheck_7012_ = !lean_is_exclusive(v___y_6965_);
if (v_isSharedCheck_7012_ == 0)
{
lean_object* v_unused_7013_; 
v_unused_7013_ = lean_ctor_get(v___y_6965_, 0);
lean_dec(v_unused_7013_);
v___x_7004_ = v___y_6965_;
v_isShared_7005_ = v_isSharedCheck_7012_;
goto v_resetjp_7003_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_6999_);
lean_inc(v_synthPendingDepth_6998_);
lean_inc(v_defEqCtx_x3f_6997_);
lean_inc(v_localInstances_6996_);
lean_inc(v_lctx_6995_);
lean_inc(v_zetaDeltaSet_6994_);
lean_dec(v___y_6965_);
v___x_7004_ = lean_box(0);
v_isShared_7005_ = v_isSharedCheck_7012_;
goto v_resetjp_7003_;
}
v_resetjp_7003_:
{
uint64_t v___x_7006_; lean_object* v___x_7007_; lean_object* v___x_7009_; 
v___x_7006_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_6992_);
v___x_7007_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_7007_, 0, v___x_6992_);
lean_ctor_set_uint64(v___x_7007_, sizeof(void*)*1, v___x_7006_);
if (v_isShared_7005_ == 0)
{
lean_ctor_set(v___x_7004_, 0, v___x_7007_);
v___x_7009_ = v___x_7004_;
goto v_reusejp_7008_;
}
else
{
lean_object* v_reuseFailAlloc_7011_; 
v_reuseFailAlloc_7011_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_7011_, 0, v___x_7007_);
lean_ctor_set(v_reuseFailAlloc_7011_, 1, v_zetaDeltaSet_6994_);
lean_ctor_set(v_reuseFailAlloc_7011_, 2, v_lctx_6995_);
lean_ctor_set(v_reuseFailAlloc_7011_, 3, v_localInstances_6996_);
lean_ctor_set(v_reuseFailAlloc_7011_, 4, v_defEqCtx_x3f_6997_);
lean_ctor_set(v_reuseFailAlloc_7011_, 5, v_synthPendingDepth_6998_);
lean_ctor_set(v_reuseFailAlloc_7011_, 6, v_customCanUnfoldPredicate_x3f_6999_);
lean_ctor_set_uint8(v_reuseFailAlloc_7011_, sizeof(void*)*7, v_trackZetaDelta_6993_);
lean_ctor_set_uint8(v_reuseFailAlloc_7011_, sizeof(void*)*7 + 1, v_univApprox_7000_);
lean_ctor_set_uint8(v_reuseFailAlloc_7011_, sizeof(void*)*7 + 2, v_inTypeClassResolution_7001_);
lean_ctor_set_uint8(v_reuseFailAlloc_7011_, sizeof(void*)*7 + 3, v_cacheInferType_7002_);
v___x_7009_ = v_reuseFailAlloc_7011_;
goto v_reusejp_7008_;
}
v_reusejp_7008_:
{
lean_object* v___x_7010_; 
v___x_7010_ = lean_apply_7(v_defEq_6962_, v_expectedType_6963_, v_vType_6964_, v___x_7009_, v___y_6966_, v___y_6967_, v___y_6968_, lean_box(0));
return v___x_7010_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___lam__5___boxed(lean_object* v___x_7028_, lean_object* v_defEq_7029_, lean_object* v_expectedType_7030_, lean_object* v_vType_7031_, lean_object* v___y_7032_, lean_object* v___y_7033_, lean_object* v___y_7034_, lean_object* v___y_7035_, lean_object* v___y_7036_){
_start:
{
uint8_t v___x_5133__boxed_7037_; lean_object* v_res_7038_; 
v___x_5133__boxed_7037_ = lean_unbox(v___x_7028_);
v_res_7038_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__5(v___x_5133__boxed_7037_, v_defEq_7029_, v_expectedType_7030_, v_vType_7031_, v___y_7032_, v___y_7033_, v___y_7034_, v___y_7035_);
return v_res_7038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith(lean_object* v_defEq_7039_, lean_object* v_expectedType_7040_, lean_object* v_vType_7041_, lean_object* v_a_7042_, lean_object* v_a_7043_, lean_object* v_a_7044_, lean_object* v_a_7045_){
_start:
{
lean_object* v___x_7047_; lean_object* v_toApplicative_7048_; lean_object* v_toFunctor_7049_; lean_object* v_toSeq_7050_; lean_object* v_toSeqLeft_7051_; lean_object* v_toSeqRight_7052_; lean_object* v___f_7053_; lean_object* v___f_7054_; lean_object* v___f_7055_; lean_object* v___f_7056_; lean_object* v___x_7057_; lean_object* v___f_7058_; lean_object* v___f_7059_; lean_object* v___f_7060_; lean_object* v___x_7061_; lean_object* v___x_7062_; lean_object* v___x_7063_; lean_object* v_toApplicative_7064_; lean_object* v___x_7066_; uint8_t v_isShared_7067_; uint8_t v_isSharedCheck_7283_; 
v___x_7047_ = lean_obj_once(&l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1, &l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1_once, _init_l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__1);
v_toApplicative_7048_ = lean_ctor_get(v___x_7047_, 0);
v_toFunctor_7049_ = lean_ctor_get(v_toApplicative_7048_, 0);
v_toSeq_7050_ = lean_ctor_get(v_toApplicative_7048_, 2);
v_toSeqLeft_7051_ = lean_ctor_get(v_toApplicative_7048_, 3);
v_toSeqRight_7052_ = lean_ctor_get(v_toApplicative_7048_, 4);
v___f_7053_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__2));
v___f_7054_ = ((lean_object*)(l___private_Lean_Meta_InferType_0__Lean_Meta_checkInferTypeCache___closed__3));
lean_inc_ref_n(v_toFunctor_7049_, 2);
v___f_7055_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_7055_, 0, v_toFunctor_7049_);
v___f_7056_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_7056_, 0, v_toFunctor_7049_);
v___x_7057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7057_, 0, v___f_7055_);
lean_ctor_set(v___x_7057_, 1, v___f_7056_);
lean_inc(v_toSeqRight_7052_);
v___f_7058_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_7058_, 0, v_toSeqRight_7052_);
lean_inc(v_toSeqLeft_7051_);
v___f_7059_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_7059_, 0, v_toSeqLeft_7051_);
lean_inc(v_toSeq_7050_);
v___f_7060_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_7060_, 0, v_toSeq_7050_);
v___x_7061_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_7061_, 0, v___x_7057_);
lean_ctor_set(v___x_7061_, 1, v___f_7053_);
lean_ctor_set(v___x_7061_, 2, v___f_7060_);
lean_ctor_set(v___x_7061_, 3, v___f_7059_);
lean_ctor_set(v___x_7061_, 4, v___f_7058_);
v___x_7062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7062_, 0, v___x_7061_);
lean_ctor_set(v___x_7062_, 1, v___f_7054_);
v___x_7063_ = l_StateRefT_x27_instMonad___redArg(v___x_7062_);
v_toApplicative_7064_ = lean_ctor_get(v___x_7063_, 0);
v_isSharedCheck_7283_ = !lean_is_exclusive(v___x_7063_);
if (v_isSharedCheck_7283_ == 0)
{
lean_object* v_unused_7284_; 
v_unused_7284_ = lean_ctor_get(v___x_7063_, 1);
lean_dec(v_unused_7284_);
v___x_7066_ = v___x_7063_;
v_isShared_7067_ = v_isSharedCheck_7283_;
goto v_resetjp_7065_;
}
else
{
lean_inc(v_toApplicative_7064_);
lean_dec(v___x_7063_);
v___x_7066_ = lean_box(0);
v_isShared_7067_ = v_isSharedCheck_7283_;
goto v_resetjp_7065_;
}
v_resetjp_7065_:
{
lean_object* v_toFunctor_7068_; lean_object* v_toSeq_7069_; lean_object* v_toSeqLeft_7070_; lean_object* v_toSeqRight_7071_; lean_object* v___x_7073_; uint8_t v_isShared_7074_; uint8_t v_isSharedCheck_7281_; 
v_toFunctor_7068_ = lean_ctor_get(v_toApplicative_7064_, 0);
v_toSeq_7069_ = lean_ctor_get(v_toApplicative_7064_, 2);
v_toSeqLeft_7070_ = lean_ctor_get(v_toApplicative_7064_, 3);
v_toSeqRight_7071_ = lean_ctor_get(v_toApplicative_7064_, 4);
v_isSharedCheck_7281_ = !lean_is_exclusive(v_toApplicative_7064_);
if (v_isSharedCheck_7281_ == 0)
{
lean_object* v_unused_7282_; 
v_unused_7282_ = lean_ctor_get(v_toApplicative_7064_, 1);
lean_dec(v_unused_7282_);
v___x_7073_ = v_toApplicative_7064_;
v_isShared_7074_ = v_isSharedCheck_7281_;
goto v_resetjp_7072_;
}
else
{
lean_inc(v_toSeqRight_7071_);
lean_inc(v_toSeqLeft_7070_);
lean_inc(v_toSeq_7069_);
lean_inc(v_toFunctor_7068_);
lean_dec(v_toApplicative_7064_);
v___x_7073_ = lean_box(0);
v_isShared_7074_ = v_isSharedCheck_7281_;
goto v_resetjp_7072_;
}
v_resetjp_7072_:
{
lean_object* v___f_7075_; lean_object* v___f_7076_; lean_object* v___f_7077_; lean_object* v___f_7078_; lean_object* v___x_7079_; lean_object* v___f_7080_; lean_object* v___f_7081_; lean_object* v___f_7082_; lean_object* v___x_7084_; 
v___f_7075_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__0));
v___f_7076_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__1));
lean_inc_ref(v_toFunctor_7068_);
v___f_7077_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_7077_, 0, v_toFunctor_7068_);
v___f_7078_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_7078_, 0, v_toFunctor_7068_);
v___x_7079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7079_, 0, v___f_7077_);
lean_ctor_set(v___x_7079_, 1, v___f_7078_);
v___f_7080_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_7080_, 0, v_toSeqRight_7071_);
v___f_7081_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_7081_, 0, v_toSeqLeft_7070_);
v___f_7082_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_7082_, 0, v_toSeq_7069_);
if (v_isShared_7074_ == 0)
{
lean_ctor_set(v___x_7073_, 4, v___f_7080_);
lean_ctor_set(v___x_7073_, 3, v___f_7081_);
lean_ctor_set(v___x_7073_, 2, v___f_7082_);
lean_ctor_set(v___x_7073_, 1, v___f_7075_);
lean_ctor_set(v___x_7073_, 0, v___x_7079_);
v___x_7084_ = v___x_7073_;
goto v_reusejp_7083_;
}
else
{
lean_object* v_reuseFailAlloc_7280_; 
v_reuseFailAlloc_7280_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_7280_, 0, v___x_7079_);
lean_ctor_set(v_reuseFailAlloc_7280_, 1, v___f_7075_);
lean_ctor_set(v_reuseFailAlloc_7280_, 2, v___f_7082_);
lean_ctor_set(v_reuseFailAlloc_7280_, 3, v___f_7081_);
lean_ctor_set(v_reuseFailAlloc_7280_, 4, v___f_7080_);
v___x_7084_ = v_reuseFailAlloc_7280_;
goto v_reusejp_7083_;
}
v_reusejp_7083_:
{
lean_object* v___x_7086_; 
if (v_isShared_7067_ == 0)
{
lean_ctor_set(v___x_7066_, 1, v___f_7076_);
lean_ctor_set(v___x_7066_, 0, v___x_7084_);
v___x_7086_ = v___x_7066_;
goto v_reusejp_7085_;
}
else
{
lean_object* v_reuseFailAlloc_7279_; 
v_reuseFailAlloc_7279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7279_, 0, v___x_7084_);
lean_ctor_set(v_reuseFailAlloc_7279_, 1, v___f_7076_);
v___x_7086_ = v_reuseFailAlloc_7279_;
goto v_reusejp_7085_;
}
v_reusejp_7085_:
{
lean_object* v_toApplicative_7087_; lean_object* v_toFunctor_7088_; lean_object* v_toSeq_7089_; lean_object* v_toSeqLeft_7090_; lean_object* v_toSeqRight_7091_; lean_object* v___f_7092_; lean_object* v___f_7093_; lean_object* v___x_7094_; lean_object* v___f_7095_; lean_object* v___f_7096_; lean_object* v___f_7097_; lean_object* v___x_7098_; lean_object* v___x_7099_; lean_object* v___x_7100_; lean_object* v___x_7101_; lean_object* v___x_7102_; lean_object* v___y_7104_; uint8_t v_okAtHigherTransparency_7105_; lean_object* v___y_7106_; lean_object* v___y_7107_; lean_object* v___y_7108_; lean_object* v___y_7109_; lean_object* v___y_7118_; lean_object* v___y_7119_; lean_object* v___y_7131_; lean_object* v___y_7132_; lean_object* v___y_7133_; lean_object* v___y_7134_; lean_object* v___y_7135_; lean_object* v___y_7136_; lean_object* v___y_7157_; lean_object* v___y_7158_; lean_object* v___y_7170_; lean_object* v___y_7171_; lean_object* v___y_7192_; lean_object* v___x_7260_; uint8_t v_transparency_7261_; uint8_t v___x_7262_; uint8_t v___x_7263_; 
v_toApplicative_7087_ = lean_ctor_get(v___x_7047_, 0);
v_toFunctor_7088_ = lean_ctor_get(v_toApplicative_7087_, 0);
v_toSeq_7089_ = lean_ctor_get(v_toApplicative_7087_, 2);
v_toSeqLeft_7090_ = lean_ctor_get(v_toApplicative_7087_, 3);
v_toSeqRight_7091_ = lean_ctor_get(v_toApplicative_7087_, 4);
lean_inc_ref_n(v_toFunctor_7088_, 2);
v___f_7092_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_7092_, 0, v_toFunctor_7088_);
v___f_7093_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_7093_, 0, v_toFunctor_7088_);
v___x_7094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7094_, 0, v___f_7092_);
lean_ctor_set(v___x_7094_, 1, v___f_7093_);
lean_inc(v_toSeqRight_7091_);
v___f_7095_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_7095_, 0, v_toSeqRight_7091_);
lean_inc(v_toSeqLeft_7090_);
v___f_7096_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_7096_, 0, v_toSeqLeft_7090_);
lean_inc(v_toSeq_7089_);
v___f_7097_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_7097_, 0, v_toSeq_7089_);
v___x_7098_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_7098_, 0, v___x_7094_);
lean_ctor_set(v___x_7098_, 1, v___f_7053_);
lean_ctor_set(v___x_7098_, 2, v___f_7097_);
lean_ctor_set(v___x_7098_, 3, v___f_7096_);
lean_ctor_set(v___x_7098_, 4, v___f_7095_);
v___x_7099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7099_, 0, v___x_7098_);
lean_ctor_set(v___x_7099_, 1, v___f_7054_);
v___x_7100_ = l_StateRefT_x27_instMonad___redArg(v___x_7099_);
v___x_7101_ = lean_alloc_closure((void*)(l_ReaderT_pure___boxed), 6, 3);
lean_closure_set(v___x_7101_, 0, lean_box(0));
lean_closure_set(v___x_7101_, 1, lean_box(0));
lean_closure_set(v___x_7101_, 2, v___x_7100_);
v___x_7102_ = l_instMonadControlTOfPure___redArg(v___x_7101_);
v___x_7260_ = l_Lean_Meta_Context_config(v_a_7042_);
v_transparency_7261_ = lean_ctor_get_uint8(v___x_7260_, 9);
lean_dec_ref(v___x_7260_);
v___x_7262_ = 3;
v___x_7263_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_7261_, v___x_7262_);
if (v___x_7263_ == 0)
{
lean_object* v_keyedConfig_7264_; uint8_t v_trackZetaDelta_7265_; lean_object* v_zetaDeltaSet_7266_; lean_object* v_lctx_7267_; lean_object* v_localInstances_7268_; lean_object* v_defEqCtx_x3f_7269_; lean_object* v_synthPendingDepth_7270_; lean_object* v_customCanUnfoldPredicate_x3f_7271_; uint8_t v_univApprox_7272_; uint8_t v_inTypeClassResolution_7273_; uint8_t v_cacheInferType_7274_; lean_object* v___x_7275_; lean_object* v___x_7276_; lean_object* v___x_7277_; 
v_keyedConfig_7264_ = lean_ctor_get(v_a_7042_, 0);
v_trackZetaDelta_7265_ = lean_ctor_get_uint8(v_a_7042_, sizeof(void*)*7);
v_zetaDeltaSet_7266_ = lean_ctor_get(v_a_7042_, 1);
v_lctx_7267_ = lean_ctor_get(v_a_7042_, 2);
v_localInstances_7268_ = lean_ctor_get(v_a_7042_, 3);
v_defEqCtx_x3f_7269_ = lean_ctor_get(v_a_7042_, 4);
v_synthPendingDepth_7270_ = lean_ctor_get(v_a_7042_, 5);
v_customCanUnfoldPredicate_x3f_7271_ = lean_ctor_get(v_a_7042_, 6);
v_univApprox_7272_ = lean_ctor_get_uint8(v_a_7042_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_7273_ = lean_ctor_get_uint8(v_a_7042_, sizeof(void*)*7 + 2);
v_cacheInferType_7274_ = lean_ctor_get_uint8(v_a_7042_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_7264_);
v___x_7275_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_7262_, v_keyedConfig_7264_);
lean_inc(v_customCanUnfoldPredicate_x3f_7271_);
lean_inc(v_synthPendingDepth_7270_);
lean_inc(v_defEqCtx_x3f_7269_);
lean_inc_ref(v_localInstances_7268_);
lean_inc_ref(v_lctx_7267_);
lean_inc(v_zetaDeltaSet_7266_);
v___x_7276_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_7276_, 0, v___x_7275_);
lean_ctor_set(v___x_7276_, 1, v_zetaDeltaSet_7266_);
lean_ctor_set(v___x_7276_, 2, v_lctx_7267_);
lean_ctor_set(v___x_7276_, 3, v_localInstances_7268_);
lean_ctor_set(v___x_7276_, 4, v_defEqCtx_x3f_7269_);
lean_ctor_set(v___x_7276_, 5, v_synthPendingDepth_7270_);
lean_ctor_set(v___x_7276_, 6, v_customCanUnfoldPredicate_x3f_7271_);
lean_ctor_set_uint8(v___x_7276_, sizeof(void*)*7, v_trackZetaDelta_7265_);
lean_ctor_set_uint8(v___x_7276_, sizeof(void*)*7 + 1, v_univApprox_7272_);
lean_ctor_set_uint8(v___x_7276_, sizeof(void*)*7 + 2, v_inTypeClassResolution_7273_);
lean_ctor_set_uint8(v___x_7276_, sizeof(void*)*7 + 3, v_cacheInferType_7274_);
lean_inc(v_a_7045_);
lean_inc_ref(v_a_7044_);
lean_inc(v_a_7043_);
lean_inc_ref(v_vType_7041_);
lean_inc_ref(v_expectedType_7040_);
lean_inc_ref(v_defEq_7039_);
v___x_7277_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__0(v_defEq_7039_, v_expectedType_7040_, v_vType_7041_, v___x_7276_, v_a_7043_, v_a_7044_, v_a_7045_);
v___y_7192_ = v___x_7277_;
goto v___jp_7191_;
}
else
{
lean_object* v___x_7278_; 
lean_inc(v_a_7045_);
lean_inc_ref(v_a_7044_);
lean_inc(v_a_7043_);
lean_inc_ref(v_a_7042_);
lean_inc_ref(v_vType_7041_);
lean_inc_ref(v_expectedType_7040_);
lean_inc_ref(v_defEq_7039_);
v___x_7278_ = l_Lean_Meta_isInstanceTypeDefEqWith___lam__0(v_defEq_7039_, v_expectedType_7040_, v_vType_7041_, v_a_7042_, v_a_7043_, v_a_7044_, v_a_7045_);
v___y_7192_ = v___x_7278_;
goto v___jp_7191_;
}
v___jp_7103_:
{
if (v_okAtHigherTransparency_7105_ == 0)
{
lean_object* v___x_7110_; lean_object* v___x_7111_; 
lean_dec(v___y_7104_);
lean_dec_ref(v___x_7102_);
lean_dec_ref(v___x_7086_);
lean_dec_ref(v_vType_7041_);
lean_dec_ref(v_expectedType_7040_);
lean_dec_ref(v_defEq_7039_);
v___x_7110_ = lean_box(v_okAtHigherTransparency_7105_);
v___x_7111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7111_, 0, v___x_7110_);
return v___x_7111_;
}
else
{
lean_object* v___x_7112_; lean_object* v___f_7113_; uint8_t v___x_7114_; lean_object* v___x_4452__overap_7115_; lean_object* v___x_7116_; 
v___x_7112_ = lean_box(v_okAtHigherTransparency_7105_);
v___f_7113_ = lean_alloc_closure((void*)(l_Lean_Meta_isInstanceTypeDefEqWith___lam__3___boxed), 10, 3);
lean_closure_set(v___f_7113_, 0, v___x_7112_);
lean_closure_set(v___f_7113_, 1, v_defEq_7039_);
lean_closure_set(v___f_7113_, 2, v_vType_7041_);
v___x_7114_ = lean_unbox(v___y_7104_);
lean_dec(v___y_7104_);
v___x_4452__overap_7115_ = l_Lean_Meta_forallTelescope___redArg(v___x_7102_, v___x_7086_, v_expectedType_7040_, v___f_7113_, v___x_7114_);
lean_inc(v___y_7109_);
lean_inc_ref(v___y_7108_);
lean_inc(v___y_7107_);
lean_inc_ref(v___y_7106_);
v___x_7116_ = lean_apply_5(v___x_4452__overap_7115_, v___y_7106_, v___y_7107_, v___y_7108_, v___y_7109_, lean_box(0));
return v___x_7116_;
}
}
v___jp_7117_:
{
if (lean_obj_tag(v___y_7119_) == 0)
{
lean_object* v_a_7120_; uint8_t v___x_7121_; 
v_a_7120_ = lean_ctor_get(v___y_7119_, 0);
lean_inc(v_a_7120_);
lean_dec_ref_known(v___y_7119_, 1);
v___x_7121_ = lean_unbox(v_a_7120_);
lean_dec(v_a_7120_);
v___y_7104_ = v___y_7118_;
v_okAtHigherTransparency_7105_ = v___x_7121_;
v___y_7106_ = v_a_7042_;
v___y_7107_ = v_a_7043_;
v___y_7108_ = v_a_7044_;
v___y_7109_ = v_a_7045_;
goto v___jp_7103_;
}
else
{
lean_object* v_a_7122_; lean_object* v___x_7124_; uint8_t v_isShared_7125_; uint8_t v_isSharedCheck_7129_; 
lean_dec(v___y_7118_);
lean_dec_ref(v___x_7102_);
lean_dec_ref(v___x_7086_);
lean_dec_ref(v_vType_7041_);
lean_dec_ref(v_expectedType_7040_);
lean_dec_ref(v_defEq_7039_);
v_a_7122_ = lean_ctor_get(v___y_7119_, 0);
v_isSharedCheck_7129_ = !lean_is_exclusive(v___y_7119_);
if (v_isSharedCheck_7129_ == 0)
{
v___x_7124_ = v___y_7119_;
v_isShared_7125_ = v_isSharedCheck_7129_;
goto v_resetjp_7123_;
}
else
{
lean_inc(v_a_7122_);
lean_dec(v___y_7119_);
v___x_7124_ = lean_box(0);
v_isShared_7125_ = v_isSharedCheck_7129_;
goto v_resetjp_7123_;
}
v_resetjp_7123_:
{
lean_object* v___x_7127_; 
if (v_isShared_7125_ == 0)
{
v___x_7127_ = v___x_7124_;
goto v_reusejp_7126_;
}
else
{
lean_object* v_reuseFailAlloc_7128_; 
v_reuseFailAlloc_7128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7128_, 0, v_a_7122_);
v___x_7127_ = v_reuseFailAlloc_7128_;
goto v_reusejp_7126_;
}
v_reusejp_7126_:
{
return v___x_7127_;
}
}
}
}
v___jp_7130_:
{
lean_object* v___x_7137_; uint8_t v_transparency_7138_; uint8_t v___x_7139_; uint8_t v___x_7140_; 
v___x_7137_ = l_Lean_Meta_Context_config(v___y_7133_);
v_transparency_7138_ = lean_ctor_get_uint8(v___x_7137_, 9);
lean_dec_ref(v___x_7137_);
v___x_7139_ = 5;
v___x_7140_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_7138_, v___x_7139_);
if (v___x_7140_ == 0)
{
lean_object* v___x_7141_; 
lean_inc(v___y_7136_);
lean_inc_ref(v___y_7135_);
lean_inc(v___y_7134_);
lean_inc_ref(v___y_7133_);
v___x_7141_ = lean_apply_5(v___y_7132_, v___y_7133_, v___y_7134_, v___y_7135_, v___y_7136_, lean_box(0));
v___y_7118_ = v___y_7131_;
v___y_7119_ = v___x_7141_;
goto v___jp_7117_;
}
else
{
lean_object* v_keyedConfig_7142_; uint8_t v_trackZetaDelta_7143_; lean_object* v_zetaDeltaSet_7144_; lean_object* v_lctx_7145_; lean_object* v_localInstances_7146_; lean_object* v_defEqCtx_x3f_7147_; lean_object* v_synthPendingDepth_7148_; lean_object* v_customCanUnfoldPredicate_x3f_7149_; uint8_t v_univApprox_7150_; uint8_t v_inTypeClassResolution_7151_; uint8_t v_cacheInferType_7152_; lean_object* v___x_7153_; lean_object* v___x_7154_; lean_object* v___x_7155_; 
v_keyedConfig_7142_ = lean_ctor_get(v___y_7133_, 0);
v_trackZetaDelta_7143_ = lean_ctor_get_uint8(v___y_7133_, sizeof(void*)*7);
v_zetaDeltaSet_7144_ = lean_ctor_get(v___y_7133_, 1);
v_lctx_7145_ = lean_ctor_get(v___y_7133_, 2);
v_localInstances_7146_ = lean_ctor_get(v___y_7133_, 3);
v_defEqCtx_x3f_7147_ = lean_ctor_get(v___y_7133_, 4);
v_synthPendingDepth_7148_ = lean_ctor_get(v___y_7133_, 5);
v_customCanUnfoldPredicate_x3f_7149_ = lean_ctor_get(v___y_7133_, 6);
v_univApprox_7150_ = lean_ctor_get_uint8(v___y_7133_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_7151_ = lean_ctor_get_uint8(v___y_7133_, sizeof(void*)*7 + 2);
v_cacheInferType_7152_ = lean_ctor_get_uint8(v___y_7133_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_7142_);
v___x_7153_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_7139_, v_keyedConfig_7142_);
lean_inc(v_customCanUnfoldPredicate_x3f_7149_);
lean_inc(v_synthPendingDepth_7148_);
lean_inc(v_defEqCtx_x3f_7147_);
lean_inc_ref(v_localInstances_7146_);
lean_inc_ref(v_lctx_7145_);
lean_inc(v_zetaDeltaSet_7144_);
v___x_7154_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_7154_, 0, v___x_7153_);
lean_ctor_set(v___x_7154_, 1, v_zetaDeltaSet_7144_);
lean_ctor_set(v___x_7154_, 2, v_lctx_7145_);
lean_ctor_set(v___x_7154_, 3, v_localInstances_7146_);
lean_ctor_set(v___x_7154_, 4, v_defEqCtx_x3f_7147_);
lean_ctor_set(v___x_7154_, 5, v_synthPendingDepth_7148_);
lean_ctor_set(v___x_7154_, 6, v_customCanUnfoldPredicate_x3f_7149_);
lean_ctor_set_uint8(v___x_7154_, sizeof(void*)*7, v_trackZetaDelta_7143_);
lean_ctor_set_uint8(v___x_7154_, sizeof(void*)*7 + 1, v_univApprox_7150_);
lean_ctor_set_uint8(v___x_7154_, sizeof(void*)*7 + 2, v_inTypeClassResolution_7151_);
lean_ctor_set_uint8(v___x_7154_, sizeof(void*)*7 + 3, v_cacheInferType_7152_);
lean_inc(v___y_7136_);
lean_inc_ref(v___y_7135_);
lean_inc(v___y_7134_);
v___x_7155_ = lean_apply_5(v___y_7132_, v___x_7154_, v___y_7134_, v___y_7135_, v___y_7136_, lean_box(0));
v___y_7118_ = v___y_7131_;
v___y_7119_ = v___x_7155_;
goto v___jp_7117_;
}
}
v___jp_7156_:
{
if (lean_obj_tag(v___y_7158_) == 0)
{
lean_object* v_a_7159_; uint8_t v___x_7160_; 
v_a_7159_ = lean_ctor_get(v___y_7158_, 0);
lean_inc(v_a_7159_);
lean_dec_ref_known(v___y_7158_, 1);
v___x_7160_ = lean_unbox(v_a_7159_);
lean_dec(v_a_7159_);
v___y_7104_ = v___y_7157_;
v_okAtHigherTransparency_7105_ = v___x_7160_;
v___y_7106_ = v_a_7042_;
v___y_7107_ = v_a_7043_;
v___y_7108_ = v_a_7044_;
v___y_7109_ = v_a_7045_;
goto v___jp_7103_;
}
else
{
lean_object* v_a_7161_; lean_object* v___x_7163_; uint8_t v_isShared_7164_; uint8_t v_isSharedCheck_7168_; 
lean_dec(v___y_7157_);
lean_dec_ref(v___x_7102_);
lean_dec_ref(v___x_7086_);
lean_dec_ref(v_vType_7041_);
lean_dec_ref(v_expectedType_7040_);
lean_dec_ref(v_defEq_7039_);
v_a_7161_ = lean_ctor_get(v___y_7158_, 0);
v_isSharedCheck_7168_ = !lean_is_exclusive(v___y_7158_);
if (v_isSharedCheck_7168_ == 0)
{
v___x_7163_ = v___y_7158_;
v_isShared_7164_ = v_isSharedCheck_7168_;
goto v_resetjp_7162_;
}
else
{
lean_inc(v_a_7161_);
lean_dec(v___y_7158_);
v___x_7163_ = lean_box(0);
v_isShared_7164_ = v_isSharedCheck_7168_;
goto v_resetjp_7162_;
}
v_resetjp_7162_:
{
lean_object* v___x_7166_; 
if (v_isShared_7164_ == 0)
{
v___x_7166_ = v___x_7163_;
goto v_reusejp_7165_;
}
else
{
lean_object* v_reuseFailAlloc_7167_; 
v_reuseFailAlloc_7167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7167_, 0, v_a_7161_);
v___x_7166_ = v_reuseFailAlloc_7167_;
goto v_reusejp_7165_;
}
v_reusejp_7165_:
{
return v___x_7166_;
}
}
}
}
v___jp_7169_:
{
lean_object* v___x_7172_; uint8_t v_transparency_7173_; uint8_t v___x_7174_; uint8_t v___x_7175_; 
v___x_7172_ = l_Lean_Meta_Context_config(v_a_7042_);
v_transparency_7173_ = lean_ctor_get_uint8(v___x_7172_, 9);
lean_dec_ref(v___x_7172_);
v___x_7174_ = 1;
v___x_7175_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_7173_, v___x_7174_);
if (v___x_7175_ == 0)
{
lean_object* v___x_7176_; 
lean_inc(v_a_7045_);
lean_inc_ref(v_a_7044_);
lean_inc(v_a_7043_);
lean_inc_ref(v_a_7042_);
v___x_7176_ = lean_apply_5(v___y_7171_, v_a_7042_, v_a_7043_, v_a_7044_, v_a_7045_, lean_box(0));
v___y_7157_ = v___y_7170_;
v___y_7158_ = v___x_7176_;
goto v___jp_7156_;
}
else
{
lean_object* v_keyedConfig_7177_; uint8_t v_trackZetaDelta_7178_; lean_object* v_zetaDeltaSet_7179_; lean_object* v_lctx_7180_; lean_object* v_localInstances_7181_; lean_object* v_defEqCtx_x3f_7182_; lean_object* v_synthPendingDepth_7183_; lean_object* v_customCanUnfoldPredicate_x3f_7184_; uint8_t v_univApprox_7185_; uint8_t v_inTypeClassResolution_7186_; uint8_t v_cacheInferType_7187_; lean_object* v___x_7188_; lean_object* v___x_7189_; lean_object* v___x_7190_; 
v_keyedConfig_7177_ = lean_ctor_get(v_a_7042_, 0);
v_trackZetaDelta_7178_ = lean_ctor_get_uint8(v_a_7042_, sizeof(void*)*7);
v_zetaDeltaSet_7179_ = lean_ctor_get(v_a_7042_, 1);
v_lctx_7180_ = lean_ctor_get(v_a_7042_, 2);
v_localInstances_7181_ = lean_ctor_get(v_a_7042_, 3);
v_defEqCtx_x3f_7182_ = lean_ctor_get(v_a_7042_, 4);
v_synthPendingDepth_7183_ = lean_ctor_get(v_a_7042_, 5);
v_customCanUnfoldPredicate_x3f_7184_ = lean_ctor_get(v_a_7042_, 6);
v_univApprox_7185_ = lean_ctor_get_uint8(v_a_7042_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_7186_ = lean_ctor_get_uint8(v_a_7042_, sizeof(void*)*7 + 2);
v_cacheInferType_7187_ = lean_ctor_get_uint8(v_a_7042_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_7177_);
v___x_7188_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_7174_, v_keyedConfig_7177_);
lean_inc(v_customCanUnfoldPredicate_x3f_7184_);
lean_inc(v_synthPendingDepth_7183_);
lean_inc(v_defEqCtx_x3f_7182_);
lean_inc_ref(v_localInstances_7181_);
lean_inc_ref(v_lctx_7180_);
lean_inc(v_zetaDeltaSet_7179_);
v___x_7189_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_7189_, 0, v___x_7188_);
lean_ctor_set(v___x_7189_, 1, v_zetaDeltaSet_7179_);
lean_ctor_set(v___x_7189_, 2, v_lctx_7180_);
lean_ctor_set(v___x_7189_, 3, v_localInstances_7181_);
lean_ctor_set(v___x_7189_, 4, v_defEqCtx_x3f_7182_);
lean_ctor_set(v___x_7189_, 5, v_synthPendingDepth_7183_);
lean_ctor_set(v___x_7189_, 6, v_customCanUnfoldPredicate_x3f_7184_);
lean_ctor_set_uint8(v___x_7189_, sizeof(void*)*7, v_trackZetaDelta_7178_);
lean_ctor_set_uint8(v___x_7189_, sizeof(void*)*7 + 1, v_univApprox_7185_);
lean_ctor_set_uint8(v___x_7189_, sizeof(void*)*7 + 2, v_inTypeClassResolution_7186_);
lean_ctor_set_uint8(v___x_7189_, sizeof(void*)*7 + 3, v_cacheInferType_7187_);
lean_inc(v_a_7045_);
lean_inc_ref(v_a_7044_);
lean_inc(v_a_7043_);
v___x_7190_ = lean_apply_5(v___y_7171_, v___x_7189_, v_a_7043_, v_a_7044_, v_a_7045_, lean_box(0));
v___y_7157_ = v___y_7170_;
v___y_7158_ = v___x_7190_;
goto v___jp_7156_;
}
}
v___jp_7191_:
{
if (lean_obj_tag(v___y_7192_) == 0)
{
lean_object* v_a_7193_; lean_object* v___x_7195_; uint8_t v_isShared_7196_; uint8_t v_isSharedCheck_7251_; 
v_a_7193_ = lean_ctor_get(v___y_7192_, 0);
v_isSharedCheck_7251_ = !lean_is_exclusive(v___y_7192_);
if (v_isSharedCheck_7251_ == 0)
{
v___x_7195_ = v___y_7192_;
v_isShared_7196_ = v_isSharedCheck_7251_;
goto v_resetjp_7194_;
}
else
{
lean_inc(v_a_7193_);
lean_dec(v___y_7192_);
v___x_7195_ = lean_box(0);
v_isShared_7196_ = v_isSharedCheck_7251_;
goto v_resetjp_7194_;
}
v_resetjp_7194_:
{
uint8_t v___x_7197_; 
v___x_7197_ = lean_unbox(v_a_7193_);
if (v___x_7197_ == 0)
{
uint8_t v___x_7198_; 
v___x_7198_ = l_Lean_Expr_isForall(v_expectedType_7040_);
if (v___x_7198_ == 0)
{
lean_object* v___x_7199_; lean_object* v___x_7201_; 
lean_dec(v_a_7193_);
lean_dec_ref(v___x_7102_);
lean_dec_ref(v___x_7086_);
lean_dec_ref(v_vType_7041_);
lean_dec_ref(v_expectedType_7040_);
lean_dec_ref(v_defEq_7039_);
v___x_7199_ = lean_box(v___x_7198_);
if (v_isShared_7196_ == 0)
{
lean_ctor_set(v___x_7195_, 0, v___x_7199_);
v___x_7201_ = v___x_7195_;
goto v_reusejp_7200_;
}
else
{
lean_object* v_reuseFailAlloc_7202_; 
v_reuseFailAlloc_7202_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7202_, 0, v___x_7199_);
v___x_7201_ = v_reuseFailAlloc_7202_;
goto v_reusejp_7200_;
}
v_reusejp_7200_:
{
return v___x_7201_;
}
}
else
{
lean_object* v_toCold_7203_; uint16_t v_optionFlags_7204_; lean_object* v___x_7205_; lean_object* v___f_7206_; uint16_t v___x_7207_; uint16_t v___x_7208_; uint16_t v___x_7209_; uint8_t v___x_7210_; 
lean_del_object(v___x_7195_);
v_toCold_7203_ = lean_ctor_get(v_a_7044_, 0);
v_optionFlags_7204_ = lean_ctor_get_uint16(v_a_7044_, sizeof(void*)*3);
v___x_7205_ = lean_box(v___x_7198_);
lean_inc_ref(v_vType_7041_);
lean_inc_ref(v_expectedType_7040_);
lean_inc_ref(v_defEq_7039_);
v___f_7206_ = lean_alloc_closure((void*)(l_Lean_Meta_isInstanceTypeDefEqWith___lam__4___boxed), 9, 4);
lean_closure_set(v___f_7206_, 0, v___x_7205_);
lean_closure_set(v___f_7206_, 1, v_defEq_7039_);
lean_closure_set(v___f_7206_, 2, v_expectedType_7040_);
lean_closure_set(v___f_7206_, 3, v_vType_7041_);
v___x_7207_ = 2;
v___x_7208_ = lean_uint16_land(v_optionFlags_7204_, v___x_7207_);
v___x_7209_ = 0;
v___x_7210_ = lean_uint16_dec_eq(v___x_7208_, v___x_7209_);
if (v___x_7210_ == 0)
{
uint16_t v___x_7211_; uint16_t v___x_7212_; uint8_t v___x_7213_; 
v___x_7211_ = 1;
v___x_7212_ = lean_uint16_land(v_optionFlags_7204_, v___x_7211_);
v___x_7213_ = lean_uint16_dec_eq(v___x_7212_, v___x_7209_);
if (v___x_7213_ == 0)
{
lean_object* v___x_7214_; lean_object* v___x_7215_; lean_object* v_toMonadRef_7216_; lean_object* v___x_7217_; uint8_t v_transparency_7218_; lean_object* v___x_7219_; lean_object* v___f_7220_; uint8_t v___x_7221_; uint8_t v___x_7222_; 
lean_dec_ref(v___f_7206_);
v___x_7214_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__5, &l_Lean_Meta_withImplicitConfig___redArg___closed__5_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__5);
v___x_7215_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__9, &l_Lean_Meta_withImplicitConfig___redArg___closed__9_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__9);
v_toMonadRef_7216_ = lean_ctor_get(v___x_7215_, 0);
v___x_7217_ = l_Lean_Meta_Context_config(v_a_7042_);
v_transparency_7218_ = lean_ctor_get_uint8(v___x_7217_, 9);
lean_dec_ref(v___x_7217_);
v___x_7219_ = lean_box(v___x_7198_);
lean_inc_ref(v_vType_7041_);
lean_inc_ref(v_expectedType_7040_);
lean_inc_ref(v_defEq_7039_);
v___f_7220_ = lean_alloc_closure((void*)(l_Lean_Meta_isInstanceTypeDefEqWith___lam__5___boxed), 9, 4);
lean_closure_set(v___f_7220_, 0, v___x_7219_);
lean_closure_set(v___f_7220_, 1, v_defEq_7039_);
lean_closure_set(v___f_7220_, 2, v_expectedType_7040_);
lean_closure_set(v___f_7220_, 3, v_vType_7041_);
v___x_7221_ = 5;
v___x_7222_ = l_Lean_Meta_TransparencyMode_lt(v_transparency_7218_, v___x_7221_);
if (v___x_7222_ == 0)
{
v___y_7131_ = v_a_7193_;
v___y_7132_ = v___f_7220_;
v___y_7133_ = v_a_7042_;
v___y_7134_ = v_a_7043_;
v___y_7135_ = v_a_7044_;
v___y_7136_ = v_a_7045_;
goto v___jp_7130_;
}
else
{
lean_object* v_options_7223_; uint8_t v_hasTrace_7224_; 
v_options_7223_ = lean_ctor_get(v_toCold_7203_, 2);
v_hasTrace_7224_ = lean_ctor_get_uint8(v_options_7223_, sizeof(void*)*1);
if (v_hasTrace_7224_ == 0)
{
v___y_7131_ = v_a_7193_;
v___y_7132_ = v___f_7220_;
v___y_7133_ = v_a_7042_;
v___y_7134_ = v_a_7043_;
v___y_7135_ = v_a_7044_;
v___y_7136_ = v_a_7045_;
goto v___jp_7130_;
}
else
{
lean_object* v_inheritedTraceOptions_7225_; lean_object* v___x_7226_; lean_object* v___x_7227_; uint8_t v___x_7228_; 
v_inheritedTraceOptions_7225_ = lean_ctor_get(v_toCold_7203_, 11);
v___x_7226_ = ((lean_object*)(l_Lean_Meta_withImplicitConfig___redArg___closed__13));
v___x_7227_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__16, &l_Lean_Meta_withImplicitConfig___redArg___closed__16_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__16);
v___x_7228_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_7225_, v_options_7223_, v___x_7227_);
if (v___x_7228_ == 0)
{
v___y_7131_ = v_a_7193_;
v___y_7132_ = v___f_7220_;
v___y_7133_ = v_a_7042_;
v___y_7134_ = v_a_7043_;
v___y_7135_ = v_a_7044_;
v___y_7136_ = v_a_7045_;
goto v___jp_7130_;
}
else
{
lean_object* v___x_7229_; lean_object* v___x_7230_; lean_object* v___x_7231_; lean_object* v___x_7232_; lean_object* v___x_7233_; lean_object* v___x_7234_; lean_object* v___x_7235_; lean_object* v___x_4594__overap_7236_; lean_object* v___x_7237_; 
v___x_7229_ = l_Lean_Meta_instAddMessageContextMetaM;
v___x_7230_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__18, &l_Lean_Meta_withImplicitConfig___redArg___closed__18_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__18);
v___x_7231_ = l_Lean_Meta_TransparencyMode_toString(v_transparency_7218_);
v___x_7232_ = l_Lean_stringToMessageData(v___x_7231_);
v___x_7233_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_7233_, 0, v___x_7230_);
lean_ctor_set(v___x_7233_, 1, v___x_7232_);
v___x_7234_ = lean_obj_once(&l_Lean_Meta_withImplicitConfig___redArg___closed__20, &l_Lean_Meta_withImplicitConfig___redArg___closed__20_once, _init_l_Lean_Meta_withImplicitConfig___redArg___closed__20);
v___x_7235_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_7235_, 0, v___x_7233_);
lean_ctor_set(v___x_7235_, 1, v___x_7234_);
lean_inc_ref(v_toMonadRef_7216_);
lean_inc_ref(v___x_7086_);
v___x_4594__overap_7236_ = l_Lean_addTrace___redArg(v___x_7086_, v___x_7214_, v_toMonadRef_7216_, v___x_7229_, v___x_7226_, v___x_7235_);
lean_inc(v_a_7045_);
lean_inc_ref(v_a_7044_);
lean_inc(v_a_7043_);
lean_inc_ref(v_a_7042_);
v___x_7237_ = lean_apply_5(v___x_4594__overap_7236_, v_a_7042_, v_a_7043_, v_a_7044_, v_a_7045_, lean_box(0));
if (lean_obj_tag(v___x_7237_) == 0)
{
lean_dec_ref_known(v___x_7237_, 1);
v___y_7131_ = v_a_7193_;
v___y_7132_ = v___f_7220_;
v___y_7133_ = v_a_7042_;
v___y_7134_ = v_a_7043_;
v___y_7135_ = v_a_7044_;
v___y_7136_ = v_a_7045_;
goto v___jp_7130_;
}
else
{
lean_object* v_a_7238_; lean_object* v___x_7240_; uint8_t v_isShared_7241_; uint8_t v_isSharedCheck_7245_; 
lean_dec_ref(v___f_7220_);
lean_dec(v_a_7193_);
lean_dec_ref(v___x_7102_);
lean_dec_ref(v___x_7086_);
lean_dec_ref(v_vType_7041_);
lean_dec_ref(v_expectedType_7040_);
lean_dec_ref(v_defEq_7039_);
v_a_7238_ = lean_ctor_get(v___x_7237_, 0);
v_isSharedCheck_7245_ = !lean_is_exclusive(v___x_7237_);
if (v_isSharedCheck_7245_ == 0)
{
v___x_7240_ = v___x_7237_;
v_isShared_7241_ = v_isSharedCheck_7245_;
goto v_resetjp_7239_;
}
else
{
lean_inc(v_a_7238_);
lean_dec(v___x_7237_);
v___x_7240_ = lean_box(0);
v_isShared_7241_ = v_isSharedCheck_7245_;
goto v_resetjp_7239_;
}
v_resetjp_7239_:
{
lean_object* v___x_7243_; 
if (v_isShared_7241_ == 0)
{
v___x_7243_ = v___x_7240_;
goto v_reusejp_7242_;
}
else
{
lean_object* v_reuseFailAlloc_7244_; 
v_reuseFailAlloc_7244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7244_, 0, v_a_7238_);
v___x_7243_ = v_reuseFailAlloc_7244_;
goto v_reusejp_7242_;
}
v_reusejp_7242_:
{
return v___x_7243_;
}
}
}
}
}
}
}
else
{
v___y_7170_ = v_a_7193_;
v___y_7171_ = v___f_7206_;
goto v___jp_7169_;
}
}
else
{
v___y_7170_ = v_a_7193_;
v___y_7171_ = v___f_7206_;
goto v___jp_7169_;
}
}
}
else
{
uint8_t v___x_7246_; lean_object* v___x_7247_; lean_object* v___x_7249_; 
lean_dec(v_a_7193_);
lean_dec_ref(v___x_7102_);
lean_dec_ref(v___x_7086_);
lean_dec_ref(v_vType_7041_);
lean_dec_ref(v_expectedType_7040_);
lean_dec_ref(v_defEq_7039_);
v___x_7246_ = 1;
v___x_7247_ = lean_box(v___x_7246_);
if (v_isShared_7196_ == 0)
{
lean_ctor_set(v___x_7195_, 0, v___x_7247_);
v___x_7249_ = v___x_7195_;
goto v_reusejp_7248_;
}
else
{
lean_object* v_reuseFailAlloc_7250_; 
v_reuseFailAlloc_7250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7250_, 0, v___x_7247_);
v___x_7249_ = v_reuseFailAlloc_7250_;
goto v_reusejp_7248_;
}
v_reusejp_7248_:
{
return v___x_7249_;
}
}
}
}
else
{
lean_object* v_a_7252_; lean_object* v___x_7254_; uint8_t v_isShared_7255_; uint8_t v_isSharedCheck_7259_; 
lean_dec_ref(v___x_7102_);
lean_dec_ref(v___x_7086_);
lean_dec_ref(v_vType_7041_);
lean_dec_ref(v_expectedType_7040_);
lean_dec_ref(v_defEq_7039_);
v_a_7252_ = lean_ctor_get(v___y_7192_, 0);
v_isSharedCheck_7259_ = !lean_is_exclusive(v___y_7192_);
if (v_isSharedCheck_7259_ == 0)
{
v___x_7254_ = v___y_7192_;
v_isShared_7255_ = v_isSharedCheck_7259_;
goto v_resetjp_7253_;
}
else
{
lean_inc(v_a_7252_);
lean_dec(v___y_7192_);
v___x_7254_ = lean_box(0);
v_isShared_7255_ = v_isSharedCheck_7259_;
goto v_resetjp_7253_;
}
v_resetjp_7253_:
{
lean_object* v___x_7257_; 
if (v_isShared_7255_ == 0)
{
v___x_7257_ = v___x_7254_;
goto v_reusejp_7256_;
}
else
{
lean_object* v_reuseFailAlloc_7258_; 
v_reuseFailAlloc_7258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_7258_, 0, v_a_7252_);
v___x_7257_ = v_reuseFailAlloc_7258_;
goto v_reusejp_7256_;
}
v_reusejp_7256_:
{
return v___x_7257_;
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
LEAN_EXPORT lean_object* l_Lean_Meta_isInstanceTypeDefEqWith___boxed(lean_object* v_defEq_7285_, lean_object* v_expectedType_7286_, lean_object* v_vType_7287_, lean_object* v_a_7288_, lean_object* v_a_7289_, lean_object* v_a_7290_, lean_object* v_a_7291_, lean_object* v_a_7292_){
_start:
{
lean_object* v_res_7293_; 
v_res_7293_ = l_Lean_Meta_isInstanceTypeDefEqWith(v_defEq_7285_, v_expectedType_7286_, v_vType_7287_, v_a_7288_, v_a_7289_, v_a_7290_, v_a_7291_);
lean_dec(v_a_7291_);
lean_dec_ref(v_a_7290_);
lean_dec(v_a_7289_);
lean_dec_ref(v_a_7288_);
return v_res_7293_;
}
}
lean_object* runtime_initialize_Lean_Data_LBool(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_LBool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_InferType(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_LBool(uint8_t builtin);
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_InferType(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_LBool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_InferType(builtin);
}
#ifdef __cplusplus
}
#endif
